package secp384k1

import (
	"math/bits"
	"sync"
)

// limbs parses a big-endian hexadecimal constant into little-endian limbs.
func limbs(s string, out []uint64) {
	for i := range out {
		out[i] = 0
	}
	for i := 0; i < len(s); i++ {
		c := s[len(s)-1-i]
		var v uint64
		switch {
		case c >= '0' && c <= '9':
			v = uint64(c - '0')
		case c >= 'a' && c <= 'f':
			v = uint64(c-'a') + 10
		default:
			panic("secp384k1: bad hex constant")
		}
		out[i/16] |= v << (uint(i%16) * 4)
	}
}

func fieldConst(s string) (f FieldVal) {
	limbs(s, f.n[:])
	return f
}

func scalarConst(s string) (k Scalar) {
	limbs(s, k.n[:])
	return k
}

func wideConst(s string) (w [7]uint64) {
	limbs(s, w[:])
	return w
}

var (
	generatorX = fieldConst("1")
	generatorY = fieldConst("74ca6fba6612e219b7e2e1100ca93b9ca808c90a692df8" +
		"1d671c842fceeaed9422614bee9aece32569bd9f8e6eef0065")

	// endoBeta is a primitive cube root of unity modulo p, and endoLambda is
	// the matching root modulo n: (endoBeta*x, y) = endoLambda*(x, y) for
	// every point on the curve.
	endoBeta = fieldConst("7096eccefa2057c85292100cf31e330d82ba2e5a7fa3ed" +
		"0d44a178f27282f01b4b1ac1a17616e57647a1cf30efa78cfc")
	endoLambda = scalarConst("1ed8c9e3ee45b84875020eea10bab47a8688231ff13" +
		"6628392fcfbfe630b58519d3a4d5bd879c1d4c5c7f45bb95b0608")

	// The lattice {(u, v) : u + lambda*v = 0 mod n} has the reduced basis
	// A = (Ax, Ay), B = (Bx, By) with determinant n. endoNegAy is -Ay and
	// endoBy is By. Both are positive.
	endoNegAy = scalarConst("706e83756048d046513ee92df4188392689ec0fea9ef" +
		"bffd")
	endoBy = scalarConst("124f9d65e2c965c89a6edff7b53adb320992dca36a1ab5d" +
		"45")

	// endoG1 = round(2^576 * By / n) and endoG2 = round(2^576 * -Ay / n).
	// Multiplying a scalar by one of them and keeping the bits above 2^576
	// approximates the division by n that the split needs, the same way
	// libsecp256k1 uses its g1 and g2 with a 384-bit shift.
	endoG1 = wideConst("124f9d65e2c965c89a6edff7b53adb320992dca36a1ab5d47" +
		"1dea021d9bcb899e0209e3a8e9b2e219d7f02eccd22ad27f")
	endoG2 = wideConst("706e83756048d046513ee92df4188392689ec0fea9efbffdc" +
		"ff6ac6f097674c092697aa13adf9d13033b6603e77d3bd8")
)

// mulShift576 returns round(k*g / 2^576) as a scalar.
func mulShift576(k *Scalar, g *[7]uint64) Scalar {
	var t [13]uint64
	for i := 0; i < 6; i++ {
		var c uint64
		for j := 0; j < 7; j++ {
			c, t[i+j] = mulAdd(k.n[i], g[j], t[i+j], c)
		}
		t[i+7] = c
	}

	// Bit 575 is the top bit of limb 8, and rounds the quotient.
	var r Scalar
	var c uint64
	r.n[0], c = bits.Add64(t[9], t[8]>>63, 0)
	r.n[1], c = bits.Add64(t[10], 0, c)
	r.n[2], c = bits.Add64(t[11], 0, c)
	r.n[3], _ = bits.Add64(t[12], 0, c)

	return r
}

// splitLambda decomposes k as k1 + k2*lambda mod n and returns the magnitudes
// of k1 and k2 together with their signs. Both magnitudes are below 2^192.
//
// Each multiplier is within 1/2 of its exact value and k is below 2^384, so
// k*g/2^576 is within 2^-193 of the exact quotient, and after rounding u and v
// are within 1/2 + 2^-193 of k*By/n and -k*Ay/n. That bounds each half by
// (1/2 + 2^-193)*(|A_i| + |B_i|), and (|A_i| + |B_i|)/2 is at most 0.8*2^192
// for this basis.
func splitLambda(k *Scalar) (k1, k2 Scalar, neg1, neg2 bool) {
	// (k1, k2) = (k, 0) - u*A - v*B with u = round(k*By/n) and
	// v = round(-k*Ay/n), so k2 = u*(-Ay) - v*By.
	u := mulShift576(k, &endoG1)
	v := mulShift576(k, &endoG2)

	var t Scalar
	k2.Mul(&u, &endoNegAy)
	k2.Sub(&k2, t.Mul(&v, &endoBy))
	k1.Sub(k, t.Mul(&k2, &endoLambda))

	if neg1 = k1.IsHigh(); neg1 {
		k1.Negate(&k1)
	}
	if neg2 = k2.IsHigh(); neg2 {
		k2.Negate(&k2)
	}

	return k1, k2, neg1, neg2
}

// wnafLen bounds the digit count of the recodings. Split scalars are below
// 2^192 and full scalars below 2^384, and the recoding may carry one bit past
// the top.
const wnafLen = 386

// wnaf writes the width-w non-adjacent form of k into out and returns the
// number of digits used. Every nonzero digit is odd, lies strictly between
// -2^(w-1) and 2^(w-1), and is followed by at least w-1 zeros.
func wnaf(out *[wnafLen]int16, k *Scalar, w uint) int {
	*out = [wnafLen]int16{}

	getBits := func(pos, count uint) uint64 {
		limb, off := pos/64, pos%64
		if limb >= 6 {
			return 0
		}
		v := k.n[limb] >> off
		if off+count > 64 && limb+1 < 6 {
			v |= k.n[limb+1] << (64 - off)
		}

		return v & (1<<count - 1)
	}

	var carry uint64
	last := 0
	for bit := uint(0); bit < wnafLen; {
		if getBits(bit, 1) == carry {
			bit++
			continue
		}

		word := getBits(bit, w) + carry
		carry = word >> (w - 1) & 1
		out[bit] = int16(int64(word) - int64(carry<<w))
		last = int(bit) + 1
		bit += w
	}

	return last
}

const (
	// windowP is the wNAF width for the variable point. Its table holds the
	// 8 odd multiples P, 3P, ..., 15P.
	windowP = 5

	// windowG is the wNAF width for the generator. Its table is built once
	// and holds the 2048 odd multiples G, 3G, ..., 4095G.
	windowG = 13

	// baseWindow is the digit width of the fixed-base table used by
	// ScalarBaseMult, which stores d*16^i*G for every digit d and position i.
	baseWindow = 4
)

var (
	genOnce sync.Once

	// genTable holds the odd multiples of G, and genTableLam the odd
	// multiples of lambda*G, which share y-coordinates with genTable.
	genTable, genTableLam []AffinePoint

	// baseTable[i][d-1] is d*16^i*G.
	baseTable [384 / baseWindow][1<<baseWindow - 1]AffinePoint
)

// oddMultiples returns P, 3P, ..., (2n-1)P in Jacobian coordinates.
func oddMultiples(p *AffinePoint, n int) []JacobianPoint {
	tbl := make([]JacobianPoint, n)
	tbl[0].SetAffine(p)

	var d JacobianPoint
	d.Double(&tbl[0])
	for i := 1; i < n; i++ {
		tbl[i].Add(&tbl[i-1], &d)
	}

	return tbl
}

// initTables builds the generator tables on first use.
func initTables() {
	g := Generator()
	genTable = batchAffine(oddMultiples(&g, 1<<(windowG-2)))
	genTableLam = make([]AffinePoint, len(genTable))
	for i := range genTable {
		genTableLam[i].X.Mul(&genTable[i].X, &endoBeta).Normalize()
		genTableLam[i].Y = genTable[i].Y
	}

	const digits = 1<<baseWindow - 1
	jac := make([]JacobianPoint, 0, len(baseTable)*digits)
	var base JacobianPoint
	base.SetAffine(&g)
	for range baseTable {
		acc := base
		for d := 0; d < digits; d++ {
			jac = append(jac, acc)
			acc.Add(&acc, &base)
		}

		// After the loop acc is 16*base, the base of the next position.
		base = acc
	}
	aff := batchAffine(jac)
	for i := range baseTable {
		copy(baseTable[i][:], aff[i*digits:])
	}
}

// ScalarBaseMult returns k*G using the fixed-base table: one mixed addition
// for each of the 96 four-bit digits of k, with no doublings.
//
// The table lookups index by secret digits and the addition is not complete,
// so this function is not constant time.
func ScalarBaseMult(k *Scalar) JacobianPoint {
	genOnce.Do(initTables)

	acc := JacobianPoint{Infinity: true}
	for i := range baseTable {
		d := k.n[i/16] >> (uint(i%16) * 4) & 0xf
		if d != 0 {
			acc.AddAffine(&acc, &baseTable[i][d-1])
		}
	}

	return acc
}

// tableSizeP is the number of odd multiples in a variable-point table.
const tableSizeP = 1 << (windowP - 2)

// oddMultiplesGlobalZ fills tbl with P, 3P, ..., 15P without a field
// inversion and returns the z-coordinate all entries share. This is the
// effective-affine technique from libsecp256k1.
//
// Let d = 2P with z-coordinate dz. The map (x, y) -> (x*dz^2, y*dz^3) carries
// the curve to an isomorphic one y^2 = x^3 + 7*dz^6 on which d is affine. The
// a = 0 formulas never read the constant term, so they work there unchanged,
// and each step of the table becomes a cheap mixed addition of d. The entries
// come out with different z-coordinates, each a known multiple of the one
// before. Scaling every entry up to the last z gives a table whose points all
// have the same z. That shared z is one more isomorphism, so the entries can
// be used as affine points, and the single correction is to multiply the
// final result's z-coordinate by the value returned here.
func oddMultiplesGlobalZ(p *AffinePoint,
	tbl *[tableSizeP]AffinePoint) FieldVal {

	var d JacobianPoint
	d.SetAffine(p)
	d.Double(&d)

	var dz2, dz3 FieldVal
	dz2.Square(&d.Z)
	dz3.Mul(&dz2, &d.Z)
	da := AffinePoint{X: d.X, Y: d.Y}

	var jac [tableSizeP]JacobianPoint
	var zr [tableSizeP]FieldVal
	jac[0].X.Mul(&p.X, &dz2)
	jac[0].Y.Mul(&p.Y, &dz3)
	jac[0].Z.SetInt(1)

	// (2i-1)P and 2P differ by a nonzero multiple of P below the group
	// order, so every addition takes the generic path and sets zr.
	for i := 1; i < tableSizeP; i++ {
		jac[i].addAffineZR(&jac[i-1], &da, &zr[i])
	}

	// zs runs through z_last/z_i from the top of the table down.
	last := tableSizeP - 1
	tbl[last] = AffinePoint{X: jac[last].X, Y: jac[last].Y}
	zs := zr[last]
	for i := last - 1; i >= 0; i-- {
		var zs2 FieldVal
		zs2.Square(&zs)
		tbl[i].X.Mul(&jac[i].X, &zs2)
		tbl[i].Y.Mul(&jac[i].Y, &zs2).Mul(&tbl[i].Y, &zs)
		tbl[i].Infinity = false
		if i > 0 {
			zs.Mul(&zs, &zr[i])
		}
	}

	var globalZ FieldVal
	globalZ.Mul(&jac[last].Z, &d.Z)

	return globalZ
}

// stream is one scalar-point pair of an interleaved multiplication.
type stream struct {
	naf   [wnafLen]int16
	len   int
	table []AffinePoint
	neg   bool

	// scaled marks a table of true affine points that must be added
	// through the shared z of the variable-point table.
	scaled bool
}

// add accumulates the stream's contribution at one bit position.
func (s *stream) add(acc *JacobianPoint, bit int, globalZ *FieldVal) {
	if bit >= s.len {
		return
	}
	d := s.naf[bit]
	if d == 0 {
		return
	}

	neg := s.neg
	if d < 0 {
		d, neg = -d, !neg
	}
	pt := s.table[d>>1]
	if neg {
		pt.Y.Negate(&pt.Y)
	}
	if s.scaled {
		acc.addAffineScaled(acc, &pt, globalZ)
	} else {
		acc.AddAffine(acc, &pt)
	}
}

// DoubleScalarMult returns a*P + b*G in variable time. This is the operation
// at the centre of ECDSA and Schnorr verification. P must be on the curve:
// the table construction relies on the group having prime order.
//
// Each scalar is split with the endomorphism into two halves of about 192
// bits, giving four streams: P, lambda*P, G and lambda*G. The streams share
// one run of about 193 doublings, and each contributes a table addition
// wherever its wNAF digit is nonzero. Either a or b may be nil.
func DoubleScalarMult(a *Scalar, p *AffinePoint, b *Scalar) JacobianPoint {
	// The streams are indexed directly, not through a slice of the array.
	// Storing the table slices through a slice makes the compiler move
	// both tables to the heap.
	var (
		streams  [4]stream
		n        int
		tbl, lam [tableSizeP]AffinePoint
		globalZ  FieldVal
		haveP    = a != nil && !a.IsZero() && !p.Infinity
	)

	if haveP {
		k1, k2, neg1, neg2 := splitLambda(a)

		// The table for lambda*P reuses the y-coordinates of the table
		// for P and scales each x-coordinate by beta.
		globalZ = oddMultiplesGlobalZ(p, &tbl)
		for i := range tbl {
			lam[i].X.Mul(&tbl[i].X, &endoBeta)
			lam[i].Y = tbl[i].Y
		}

		streams[0].table, streams[0].neg = tbl[:], neg1
		streams[0].len = wnaf(&streams[0].naf, &k1, windowP)
		streams[1].table, streams[1].neg = lam[:], neg2
		streams[1].len = wnaf(&streams[1].naf, &k2, windowP)
		n = 2
	}

	if b != nil && !b.IsZero() {
		genOnce.Do(initTables)
		k1, k2, neg1, neg2 := splitLambda(b)

		streams[n].table, streams[n].neg = genTable, neg1
		streams[n].len = wnaf(&streams[n].naf, &k1, windowG)
		streams[n].scaled = haveP
		streams[n+1].table, streams[n+1].neg = genTableLam, neg2
		streams[n+1].len = wnaf(&streams[n+1].naf, &k2, windowG)
		streams[n+1].scaled = haveP
		n += 2
	}

	top := 0
	for i := 0; i < n; i++ {
		top = max(top, streams[i].len)
	}

	acc := JacobianPoint{Infinity: true}
	for bit := top - 1; bit >= 0; bit-- {
		acc.Double(&acc)
		for i := 0; i < n; i++ {
			streams[i].add(&acc, bit, &globalZ)
		}
	}
	if haveP && !acc.Infinity {
		acc.Z.Mul(&acc.Z, &globalZ)
	}

	return acc
}

// ScalarMult returns k*P in variable time, using the endomorphism split.
func ScalarMult(k *Scalar, p *AffinePoint) JacobianPoint {
	return DoubleScalarMult(k, p, nil)
}

// scalarMultPlain returns k*P with a single width-5 wNAF over the full
// scalar and no endomorphism. It exists to measure what the split buys.
func scalarMultPlain(k *Scalar, p *AffinePoint) JacobianPoint {
	if p.Infinity {
		return JacobianPoint{Infinity: true}
	}

	var tbl [tableSizeP]AffinePoint
	globalZ := oddMultiplesGlobalZ(p, &tbl)

	s := stream{table: tbl[:]}
	s.len = wnaf(&s.naf, k, windowP)

	acc := JacobianPoint{Infinity: true}
	for bit := s.len - 1; bit >= 0; bit-- {
		acc.Double(&acc)
		s.add(&acc, bit, nil)
	}
	if !acc.Infinity {
		acc.Z.Mul(&acc.Z, &globalZ)
	}

	return acc
}
