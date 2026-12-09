package secp384k1

import "math/bits"

// This file is a port of libsecp256k1's modinv64 to 384-bit moduli. It
// computes modular inverses with the Bernstein-Yang "safegcd" divsteps, run
// in batches of 62 so that each batch works on single words and the
// full-width values are only touched once per batch.
//
// There are two drivers. modInvVar stops as soon as g reaches zero and skips
// runs of zero bits, so its running time depends on the input. modInv runs a
// fixed number of branch-free divsteps and is the one for secrets.

// m62 masks the low 62 bits of a word.
const m62 = 1<<62 - 1

// signed62 is a signed integer in seven limbs of 62 bits, least significant
// first. Limbs may be negative while a computation is in flight.
type signed62 [7]int64

// modInfo holds a modulus in signed62 form and its inverse modulo 2^62.
type modInfo struct {
	modulus signed62
	inv62   uint64
}

// trans is the transition matrix of a batch of 62 divsteps, scaled by 2^62.
type trans struct {
	u, v, q, r int64
}

// int128 is a signed 128-bit accumulator.
type int128 struct {
	hi int64
	lo uint64
}

// addMul adds the signed product a*b to c.
func (c *int128) addMul(a, b int64) {
	hi, lo := bits.Mul64(uint64(a), uint64(b))

	// Correct the unsigned high word to the signed product.
	hi -= uint64(a>>63) & uint64(b)
	hi -= uint64(b>>63) & uint64(a)

	var carry uint64
	c.lo, carry = bits.Add64(c.lo, lo, 0)
	c.hi = int64(uint64(c.hi) + hi + carry)
}

// shr62 shifts c right by 62 bits, keeping the sign.
func (c *int128) shr62() {
	c.lo = c.lo>>62 | uint64(c.hi)<<2
	c.hi >>= 62
}

// toSigned62 converts six 64-bit limbs to signed62.
func toSigned62(a *[6]uint64) signed62 {
	return signed62{
		int64(a[0] & m62),
		int64((a[0]>>62 | a[1]<<2) & m62),
		int64((a[1]>>60 | a[2]<<4) & m62),
		int64((a[2]>>58 | a[3]<<6) & m62),
		int64((a[3]>>56 | a[4]<<8) & m62),
		int64((a[4]>>54 | a[5]<<10) & m62),
		int64(a[5] >> 52),
	}
}

// fromSigned62 converts a normalized signed62, with every limb in [0, 2^62),
// back to six 64-bit limbs.
func fromSigned62(v *signed62) [6]uint64 {
	return [6]uint64{
		uint64(v[0]) | uint64(v[1])<<62,
		uint64(v[1])>>2 | uint64(v[2])<<60,
		uint64(v[2])>>4 | uint64(v[3])<<58,
		uint64(v[3])>>6 | uint64(v[4])<<56,
		uint64(v[4])>>8 | uint64(v[5])<<54,
		uint64(v[5])>>10 | uint64(v[6])<<52,
	}
}

// newModInfo builds the modInfo for an odd modulus.
func newModInfo(m *[6]uint64) modInfo {
	// Newton iteration for the inverse of m modulo 2^64. Each step doubles
	// the number of correct low bits, starting from the three that x = m
	// has for any odd m.
	x := m[0]
	for i := 0; i < 6; i++ {
		x *= 2 - m[0]*x
	}

	return modInfo{modulus: toSigned62(m), inv62: x & m62}
}

// divsteps62Var runs 62 divsteps on the low words of f and g and returns the
// new eta and the transition matrix. eta is minus the delta of the paper.
func divsteps62Var(eta int64, f0, g0 uint64) (int64, trans) {
	var u, v, q, r uint64 = 1, 0, 0, 1
	f, g := f0, g0
	i := 62

	for {
		// Strip the trailing zeros of g, at most i of them.
		zeros := bits.TrailingZeros64(g | ^uint64(0)<<uint(i))
		g >>= uint(zeros)
		u <<= uint(zeros)
		v <<= uint(zeros)
		eta -= int64(zeros)
		i -= zeros
		if i == 0 {
			break
		}

		// Both f and g are odd here. Pick a multiple w of f that
		// clears as many low bits of g as the remaining budget allows.
		var w uint64
		if eta < 0 {
			eta = -eta
			f, g = g, -f
			u, q = q, -u
			v, r = r, -v

			limit := int64(i)
			if eta+1 < limit {
				limit = eta + 1
			}
			mask := (^uint64(0) >> uint(64-limit)) & 63

			// f*(f*f - 2) is the inverse of -f modulo 64.
			w = (f * g * (f*f - 2)) & mask
		} else {
			limit := int64(i)
			if eta+1 < limit {
				limit = eta + 1
			}
			mask := (^uint64(0) >> uint(64-limit)) & 15

			// w is the inverse of -f modulo 16.
			w = f + ((f+1)&4)<<1
			w = (-w * g) & mask
		}

		g += f * w
		q += u * w
		r += v * w
	}

	return eta, trans{int64(u), int64(v), int64(q), int64(r)}
}

// updateDE applies the transition matrix to (d, e) modulo the modulus:
// (d, e) becomes t*(d, e)/2^62. Inputs and outputs lie in (-2m, m).
func updateDE(d, e *signed62, t *trans, info *modInfo) {
	u, v, q, r := t.u, t.v, t.q, t.r
	sd, se := d[6]>>63, e[6]>>63

	// Start from the multiples of the modulus that bring negative inputs
	// back into range.
	md := (u & sd) + (v & se)
	me := (q & sd) + (r & se)

	var cd, ce int128
	cd.addMul(u, d[0])
	cd.addMul(v, e[0])
	ce.addMul(q, d[0])
	ce.addMul(r, e[0])

	// Adjust them so that the low 62 bits of both sums cancel.
	md -= int64((info.inv62*cd.lo + uint64(md)) & m62)
	me -= int64((info.inv62*ce.lo + uint64(me)) & m62)

	cd.addMul(info.modulus[0], md)
	ce.addMul(info.modulus[0], me)
	cd.shr62()
	ce.shr62()

	for i := 1; i < 7; i++ {
		cd.addMul(u, d[i])
		cd.addMul(v, e[i])
		cd.addMul(info.modulus[i], md)
		ce.addMul(q, d[i])
		ce.addMul(r, e[i])
		ce.addMul(info.modulus[i], me)

		d[i-1] = int64(cd.lo & m62)
		e[i-1] = int64(ce.lo & m62)
		cd.shr62()
		ce.shr62()
	}
	d[6] = int64(cd.lo)
	e[6] = int64(ce.lo)
}

// updateFG applies the transition matrix to the low n limbs of (f, g):
// (f, g) becomes t*(f, g)/2^62, which is exact.
func updateFG(n int, f, g *signed62, t *trans) {
	u, v, q, r := t.u, t.v, t.q, t.r

	var cf, cg int128
	cf.addMul(u, f[0])
	cf.addMul(v, g[0])
	cg.addMul(q, f[0])
	cg.addMul(r, g[0])
	cf.shr62()
	cg.shr62()

	for i := 1; i < n; i++ {
		cf.addMul(u, f[i])
		cf.addMul(v, g[i])
		cg.addMul(q, f[i])
		cg.addMul(r, g[i])

		f[i-1] = int64(cf.lo & m62)
		g[i-1] = int64(cg.lo & m62)
		cf.shr62()
		cg.shr62()
	}
	f[n-1] = int64(cf.lo)
	g[n-1] = int64(cg.lo)
}

// normalize62 brings r from (-2m, m) into [0, m), negating it first when
// sign is negative.
func normalize62(r *signed62, sign int64, info *modInfo) {
	condAdd := r[6] >> 63
	for i := range r {
		r[i] += info.modulus[i] & condAdd
	}

	condNeg := sign >> 63
	for i := range r {
		r[i] = (r[i] ^ condNeg) - condNeg
	}
	for i := 0; i < 6; i++ {
		r[i+1] += r[i] >> 62
		r[i] &= m62
	}

	condAdd = r[6] >> 63
	for i := range r {
		r[i] += info.modulus[i] & condAdd
	}
	for i := 0; i < 6; i++ {
		r[i+1] += r[i] >> 62
		r[i] &= m62
	}
}

// ctBatches is the number of 62-divstep batches the constant-time inverse
// runs. Theorem 11.2 of Bernstein and Yang, "Fast constant-time gcd
// computation and modular inversion", bounds the divsteps needed for inputs
// of at most d >= 46 bits by floor((49d + 57)/17). For d = 384 that is 1110,
// and 18 batches give 1116.
//
// libsecp256k1 now uses a variant that starts delta at 1/2 and needs fewer
// steps, but its bound was established by a computation specific to 256
// bits. The original variant is used here because its bound is a theorem
// for every size.
const ctBatches = 18

// divsteps62 runs 62 divsteps on the low words of f and g without branching
// and returns the new eta and the transition matrix. eta is minus the delta
// of the paper.
func divsteps62(eta int64, f0, g0 uint64) (int64, trans) {
	var u, v, q, r uint64 = 1, 0, 0, 1
	f, g := f0, g0

	for i := 0; i < 62; i++ {
		// c1 is set when eta < 0, that is delta > 0, and c2 when g
		// is odd.
		c1 := uint64(eta >> 63)
		c2 := -(g & 1)

		// x, y, z are f, u, v, negated when delta > 0.
		x := (f ^ c1) - c1
		y := (u ^ c1) - c1
		z := (v ^ c1) - c1

		// Add them into g, q, r when g is odd, making g even.
		g += x & c2
		q += y & c2
		r += z & c2

		// When delta > 0 and g was odd, negate eta and move the old
		// g, q, r into f, u, v. Either way eta drops by one.
		c1 &= c2
		eta = int64((uint64(eta) ^ c1) - (c1 + 1))
		f += g & c1
		u += q & c1
		v += r & c1

		g >>= 1
		u <<= 1
		v <<= 1
	}

	return eta, trans{int64(u), int64(v), int64(q), int64(r)}
}

// modInv sets x to its inverse modulo the modulus of info. Its sequence of
// operations doesn't depend on x. x must be below the modulus. The inverse
// of zero is zero.
func modInv(x *[6]uint64, info *modInfo) {
	var d signed62
	e := signed62{1}
	f := info.modulus
	g := toSigned62(x)
	eta := int64(-1)

	for i := 0; i < ctBatches; i++ {
		var t trans
		eta, t = divsteps62(eta, uint64(f[0]), uint64(g[0]))
		updateDE(&d, &e, &t, info)
		updateFG(7, &f, &g, &t)
	}

	// g is now zero and f is plus or minus the gcd, which is one for a
	// nonzero x. d is the inverse up to that sign.
	normalize62(&d, f[6], info)
	*x = fromSigned62(&d)
}

// modInvVar sets x to its inverse modulo the modulus of info, in variable
// time. x must be below the modulus. The inverse of zero is zero.
func modInvVar(x *[6]uint64, info *modInfo) {
	var d signed62
	e := signed62{1}
	f := info.modulus
	g := toSigned62(x)
	n := 7
	eta := int64(-1)

	for {
		var t trans
		eta, t = divsteps62Var(eta, uint64(f[0]), uint64(g[0]))
		updateDE(&d, &e, &t, info)
		updateFG(n, &f, &g, &t)

		// Done once g is zero.
		if g[0] == 0 {
			var rest int64
			for j := 1; j < n; j++ {
				rest |= g[j]
			}
			if rest == 0 {
				break
			}
		}

		// Drop the top limb once it is only sign extension in both f
		// and g.
		fn, gn := f[n-1], g[n-1]
		cond := (int64(n) - 2) >> 63
		cond |= fn ^ (fn >> 63)
		cond |= gn ^ (gn >> 63)
		if cond == 0 {
			f[n-2] |= int64(uint64(fn) << 62)
			g[n-2] |= int64(uint64(gn) << 62)
			n--
		}
	}

	// f is now plus or minus one, and d is the inverse up to that sign.
	normalize62(&d, f[n-1], info)
	*x = fromSigned62(&d)
}

var (
	fieldModInfo  = newModInfo(&fieldP)
	scalarModInfo = newModInfo(&scalarN)
)

// fieldP is the field prime as six limbs.
var fieldP = [6]uint64{
	1<<64 - fieldC, 1<<64 - 1, 1<<64 - 1, 1<<64 - 1, 1<<64 - 1,
	1<<64 - 1,
}

// InverseVar sets f = 1/a and returns f, in variable time. It must only be
// used on public values. The inverse of zero is zero.
func (f *FieldVal) InverseVar(a *FieldVal) *FieldVal {
	t := *a
	t.Normalize()
	modInvVar(&t.n, &fieldModInfo)
	*f = t

	return f
}

// InverseVar sets s = 1/a and returns s, in variable time. It must only be
// used on public values. The inverse of zero is zero.
func (s *Scalar) InverseVar(a *Scalar) *Scalar {
	t := *a
	modInvVar(&t.n, &scalarModInfo)
	*s = t

	return s
}
