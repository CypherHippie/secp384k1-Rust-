package secp384k1

import (
	"encoding/binary"
	"math/bits"
)

// Scalar is an integer modulo the group order n, stored as six 64-bit limbs
// in little-endian order. Unlike a FieldVal it is always fully reduced.
type Scalar struct {
	n [6]uint64
}

var (
	// scalarN is the group order.
	scalarN = [6]uint64{
		0x36432c91592e0c71, 0x0362ea374cbd1d51, 0x267ad6b9071c1733,
		0xfffffffffffffffe, 0xffffffffffffffff, 0xffffffffffffffff,
	}

	// scalarD is 2^384 - n. It has 193 bits, so 2^384 = scalarD mod n lets a
	// wide value fold down by almost three limbs per round, the way
	// libsecp256k1 reduces a 512-bit product with its 129-bit complement.
	scalarD = [4]uint64{
		0xc9bcd36ea6d1f38f, 0xfc9d15c8b342e2ae, 0xd9852946f8e3e8cc, 1,
	}

	// scalarHalfN is (n - 1)/2, the largest scalar that counts as low.
	scalarHalfN = [6]uint64{
		0x9b219648ac970638, 0x81b1751ba65e8ea8, 0x133d6b5c838e0b99,
		0xffffffffffffffff, 0xffffffffffffffff, 0x7fffffffffffffff,
	}
)

// addD sets r = a + m*scalarD over six limbs and returns the carry out.
func addD(r, a *[6]uint64, m uint64) uint64 {
	var c uint64
	c, r[0] = mulAdd(m, scalarD[0], a[0], 0)
	c, r[1] = mulAdd(m, scalarD[1], a[1], c)
	c, r[2] = mulAdd(m, scalarD[2], a[2], c)
	c, r[3] = mulAdd(m, scalarD[3], a[3], c)
	r[4], c = bits.Add64(a[4], c, 0)
	r[5], c = bits.Add64(a[5], 0, c)

	return c
}

// reduceOnce subtracts n from the 385-bit value (top, s) when it is at least
// n. The input must be below 2n.
func (s *Scalar) reduceOnce(top uint64) {
	// s - n = s + scalarD - 2^384. The subtraction applies when the sum
	// carries out, or when the value already had its 385th bit set.
	var t [6]uint64
	c := addD(&t, &s.n, 1)

	mask := -(c | top)
	for i := range s.n {
		s.n[i] ^= mask & (s.n[i] ^ t[i])
	}
}

// reduceWide sets s to the 768-bit value t modulo n.
func (s *Scalar) reduceWide(t *[12]uint64) {
	// Round one: fold the top six limbs. With scalarD below 2^193 the
	// result is below 2^384 + 2^577, which fits ten limbs.
	var a [10]uint64
	copy(a[:6], t[:6])
	for i := 0; i < 6; i++ {
		var c uint64
		c, a[i] = mulAdd(t[6+i], scalarD[0], a[i], 0)
		c, a[i+1] = mulAdd(t[6+i], scalarD[1], a[i+1], c)
		c, a[i+2] = mulAdd(t[6+i], scalarD[2], a[i+2], c)
		c, a[i+3] = mulAdd(t[6+i], scalarD[3], a[i+3], c)
		for j := i + 4; j < 10; j++ {
			a[j], c = bits.Add64(a[j], c, 0)
		}
	}

	// Round two: fold the top four limbs, which hold a value below 2^194.
	// The result is below 2^384 + 2^387, so the seventh limb stays below 9.
	var b [7]uint64
	copy(b[:6], a[:6])
	for i := 0; i < 4; i++ {
		var c uint64
		c, b[i] = mulAdd(a[6+i], scalarD[0], b[i], 0)
		c, b[i+1] = mulAdd(a[6+i], scalarD[1], b[i+1], c)
		c, b[i+2] = mulAdd(a[6+i], scalarD[2], b[i+2], c)
		c, b[i+3] = mulAdd(a[6+i], scalarD[3], b[i+3], c)
		for j := i + 4; j < 7; j++ {
			b[j], c = bits.Add64(b[j], c, 0)
		}
	}

	// Round three: fold the small seventh limb. This can carry out once.
	var lo [6]uint64
	copy(lo[:], b[:6])
	c := addD(&s.n, &lo, b[6])

	// Round four: a carry leaves the low limbs below 9*scalarD, so folding
	// it cannot carry again.
	lo = s.n
	addD(&s.n, &lo, c)

	s.reduceOnce(0)
}

// Mul sets s = a*b mod n and returns s.
func (s *Scalar) Mul(a, b *Scalar) *Scalar {
	var t [12]uint64
	mul6(&t, &a.n, &b.n)
	s.reduceWide(&t)

	return s
}

// Square sets s = a^2 mod n and returns s.
func (s *Scalar) Square(a *Scalar) *Scalar {
	var t [12]uint64
	sqr6(&t, &a.n)
	s.reduceWide(&t)

	return s
}

// Add sets s = a + b mod n and returns s.
func (s *Scalar) Add(a, b *Scalar) *Scalar {
	var c uint64
	s.n[0], c = bits.Add64(a.n[0], b.n[0], 0)
	s.n[1], c = bits.Add64(a.n[1], b.n[1], c)
	s.n[2], c = bits.Add64(a.n[2], b.n[2], c)
	s.n[3], c = bits.Add64(a.n[3], b.n[3], c)
	s.n[4], c = bits.Add64(a.n[4], b.n[4], c)
	s.n[5], c = bits.Add64(a.n[5], b.n[5], c)
	s.reduceOnce(c)

	return s
}

// Negate sets s = -a mod n and returns s.
func (s *Scalar) Negate(a *Scalar) *Scalar {
	nonzero := a.n[0] | a.n[1] | a.n[2] | a.n[3] | a.n[4] | a.n[5]
	mask := -((nonzero | -nonzero) >> 63)

	var bw uint64
	var t [6]uint64
	for i := range t {
		t[i], bw = bits.Sub64(scalarN[i], a.n[i], bw)
	}
	for i := range t {
		s.n[i] = t[i] & mask
	}

	return s
}

// Sub sets s = a - b mod n and returns s.
func (s *Scalar) Sub(a, b *Scalar) *Scalar {
	var nb Scalar
	return s.Add(a, nb.Negate(b))
}

// IsZero reports whether s is zero.
func (s *Scalar) IsZero() bool {
	return s.n[0]|s.n[1]|s.n[2]|s.n[3]|s.n[4]|s.n[5] == 0
}

// Equal reports whether s and a are the same scalar.
func (s *Scalar) Equal(a *Scalar) bool {
	return s.n == a.n
}

// IsHigh reports whether s exceeds (n - 1)/2.
func (s *Scalar) IsHigh() bool {
	var bw uint64
	for i := range s.n {
		_, bw = bits.Sub64(scalarHalfN[i], s.n[i], bw)
	}

	return bw == 1
}

// SetInt sets s to a small integer and returns s.
func (s *Scalar) SetInt(v uint64) *Scalar {
	s.n = [6]uint64{v}
	return s
}

// SetBytes sets s to the 48-byte big-endian integer b reduced modulo n, and
// returns s. It reports whether b was already below n.
func (s *Scalar) SetBytes(b *[48]byte) (*Scalar, bool) {
	for i := 0; i < 6; i++ {
		s.n[i] = binary.BigEndian.Uint64(b[40-8*i:])
	}
	before := s.n
	s.reduceOnce(0)

	return s, before == s.n
}

// Bytes returns the 48-byte big-endian encoding of s.
func (s *Scalar) Bytes() [48]byte {
	var b [48]byte
	for i := 0; i < 6; i++ {
		binary.BigEndian.PutUint64(b[40-8*i:], s.n[i])
	}

	return b
}

// Inverse sets s = 1/a and returns s, with a sequence of operations that
// doesn't depend on a. It uses the constant-time safegcd in modinv.go. The
// inverse of zero is zero.
func (s *Scalar) Inverse(a *Scalar) *Scalar {
	t := *a
	modInv(&t.n, &scalarModInfo)
	*s = t

	return s
}

// inverseFermat sets s = a^(n-2) and returns s, with a fixed 4-bit window
// over the public exponent. It is kept as an independent check on the safegcd
// inverses.
func (s *Scalar) inverseFermat(a *Scalar) *Scalar {
	var table [16]Scalar
	table[0].SetInt(1)
	table[1] = *a
	for i := 2; i < 16; i++ {
		table[i].Mul(&table[i-1], a)
	}

	// n - 2 only changes the low limb of n.
	exp := scalarN
	exp[0] -= 2

	var r Scalar
	r.SetInt(1)
	for i := 95; i >= 0; i-- {
		r.Square(&r)
		r.Square(&r)
		r.Square(&r)
		r.Square(&r)
		if d := exp[i/16] >> (uint(i%16) * 4) & 0xf; d != 0 {
			r.Mul(&r, &table[d])
		}
	}
	*s = r

	return s
}

// bitLen returns the number of significant bits in s.
func (s *Scalar) bitLen() int {
	for i := 5; i >= 0; i-- {
		if s.n[i] != 0 {
			return i*64 + bits.Len64(s.n[i])
		}
	}

	return 0
}
