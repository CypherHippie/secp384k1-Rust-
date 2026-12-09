package secp384k1

import (
	"encoding/binary"
	"math/bits"
)

// fieldC is the constant in the field prime p = 2^384 - fieldC. Since 2^384
// = fieldC mod p, a 768-bit product lo + 2^384*hi reduces to lo + fieldC*hi
// with six single-word multiplications. The constant has 28 bits, so the
// carry out of that fold is below 2^29 and a second, one-limb fold finishes
// the reduction.
const fieldC = 225114369

// FieldVal is an element of the field of integers modulo p = 2^384 -
// 225114369,
// stored as six 64-bit limbs in little-endian order.
//
// libsecp256k1 uses 5x52 limbs because portable C cannot reach the carry flag,
// and the spare bits let it defer carries. Go exposes add-with-carry and the
// full 64x64 product through math/bits, and the compiler turns both into
// single instructions. That makes saturated limbs the better fit here: a
// multiplication is 36 word products instead of the 49 that seven 56-bit limbs
// would take.
//
// A FieldVal is weakly reduced. Every operation returns a value in [0, 2^384),
// which may exceed p by less than fieldC. Normalize brings it into [0, p).
// Operations accept weakly reduced inputs, so normalization is only needed
// before comparing or serializing.
type FieldVal struct {
	n [6]uint64
}

// mulAdd returns a*b + t + c as a two-word value. The sum cannot overflow 128
// bits because (2^64-1)^2 + 2*(2^64-1) = 2^128 - 1.
func mulAdd(a, b, t, c uint64) (hi, lo uint64) {
	hi, lo = bits.Mul64(a, b)
	var cc uint64
	lo, cc = bits.Add64(lo, t, 0)
	hi += cc
	lo, cc = bits.Add64(lo, c, 0)
	hi += cc

	return hi, lo
}

// mul6 sets t to the 768-bit product a*b.
//
// Each row a[i]*b is added in two carry chains, one for the low words of the
// six products and one for the high words. A chain of plain add-with-carry
// steps compiles to consecutive ADCS instructions, where the textbook
// multiply-accumulate step needs two separate carries per product. On arm64
// this roughly halves the time of the product.
func mul6(t *[12]uint64, a, b *[6]uint64) {
	b0, b1, b2, b3, b4, b5 := b[0], b[1], b[2], b[3], b[4], b[5]

	var t0, t1, t2, t3, t4, t5, c, d uint64
	{
		ai := a[0]
		h0, l0 := bits.Mul64(ai, b0)
		h1, l1 := bits.Mul64(ai, b1)
		h2, l2 := bits.Mul64(ai, b2)
		h3, l3 := bits.Mul64(ai, b3)
		h4, l4 := bits.Mul64(ai, b4)
		h5, l5 := bits.Mul64(ai, b5)

		t[0] = l0
		t0, c = bits.Add64(l1, h0, 0)
		t1, c = bits.Add64(l2, h1, c)
		t2, c = bits.Add64(l3, h2, c)
		t3, c = bits.Add64(l4, h3, c)
		t4, c = bits.Add64(l5, h4, c)
		t5 = h5 + c
	}

	// t0..t5 hold the six words of the running sum above t[i-1].
	for i := 1; i < 6; i++ {
		ai := a[i]
		h0, l0 := bits.Mul64(ai, b0)
		h1, l1 := bits.Mul64(ai, b1)
		h2, l2 := bits.Mul64(ai, b2)
		h3, l3 := bits.Mul64(ai, b3)
		h4, l4 := bits.Mul64(ai, b4)
		h5, l5 := bits.Mul64(ai, b5)

		t0, c = bits.Add64(t0, l0, 0)
		t1, c = bits.Add64(t1, l1, c)
		t2, c = bits.Add64(t2, l2, c)
		t3, c = bits.Add64(t3, l3, c)
		t4, c = bits.Add64(t4, l4, c)
		t5, c = bits.Add64(t5, l5, c)
		t[i] = t0

		// The row sum fits in seven words, so the top word h5 + c + d
		// cannot overflow.
		t0, d = bits.Add64(t1, h0, 0)
		t1, d = bits.Add64(t2, h1, d)
		t2, d = bits.Add64(t3, h2, d)
		t3, d = bits.Add64(t4, h3, d)
		t4, d = bits.Add64(t5, h4, d)
		t5 = h5 + c + d
	}
	t[6], t[7], t[8], t[9], t[10], t[11] = t0, t1, t2, t3, t4, t5
}

// sqr6 sets t to the 768-bit square a*a. It computes the 15 products a[i]*a[j]
// with i < j once, doubles them, and adds the six squares a[i]^2, for 21 word
// products instead of 36. The cross products use the same two carry chains
// per row as mul6.
func sqr6(t *[12]uint64, a *[6]uint64) {
	a0, a1, a2, a3, a4, a5 := a[0], a[1], a[2], a[3], a[4], a[5]

	var c, d uint64

	// Row 0: a0 * (a1..a5) lands in words 1..6.
	h1, l1 := bits.Mul64(a0, a1)
	h2, l2 := bits.Mul64(a0, a2)
	h3, l3 := bits.Mul64(a0, a3)
	h4, l4 := bits.Mul64(a0, a4)
	h5, l5 := bits.Mul64(a0, a5)
	u1 := l1
	u2, c := bits.Add64(l2, h1, 0)
	u3, c := bits.Add64(l3, h2, c)
	u4, c := bits.Add64(l4, h3, c)
	u5, c := bits.Add64(l5, h4, c)
	u6 := h5 + c

	// Row 1: a1 * (a2..a5) lands in words 3..7.
	h2, l2 = bits.Mul64(a1, a2)
	h3, l3 = bits.Mul64(a1, a3)
	h4, l4 = bits.Mul64(a1, a4)
	h5, l5 = bits.Mul64(a1, a5)
	u3, c = bits.Add64(u3, l2, 0)
	u4, c = bits.Add64(u4, l3, c)
	u5, c = bits.Add64(u5, l4, c)
	u6, c = bits.Add64(u6, l5, c)
	u4, d = bits.Add64(u4, h2, 0)
	u5, d = bits.Add64(u5, h3, d)
	u6, d = bits.Add64(u6, h4, d)
	u7 := h5 + c + d

	// Row 2: a2 * (a3..a5) lands in words 5..8.
	h3, l3 = bits.Mul64(a2, a3)
	h4, l4 = bits.Mul64(a2, a4)
	h5, l5 = bits.Mul64(a2, a5)
	u5, c = bits.Add64(u5, l3, 0)
	u6, c = bits.Add64(u6, l4, c)
	u7, c = bits.Add64(u7, l5, c)
	u6, d = bits.Add64(u6, h3, 0)
	u7, d = bits.Add64(u7, h4, d)
	u8 := h5 + c + d

	// Row 3: a3 * (a4, a5) lands in words 7..9.
	h4, l4 = bits.Mul64(a3, a4)
	h5, l5 = bits.Mul64(a3, a5)
	u7, c = bits.Add64(u7, l4, 0)
	u8, c = bits.Add64(u8, l5, c)
	u8, d = bits.Add64(u8, h4, 0)
	u9 := h5 + c + d

	// Row 4: a4 * a5 lands in words 9..10.
	h5, l5 = bits.Mul64(a4, a5)
	u9, c = bits.Add64(u9, l5, 0)
	u10 := h5 + c

	// Double the cross terms. Shifts keep the eleven words independent of
	// each other, where an add chain would put a carry through all of them.
	u11 := u10 >> 63
	u10 = u10<<1 | u9>>63
	u9 = u9<<1 | u8>>63
	u8 = u8<<1 | u7>>63
	u7 = u7<<1 | u6>>63
	u6 = u6<<1 | u5>>63
	u5 = u5<<1 | u4>>63
	u4 = u4<<1 | u3>>63
	u3 = u3<<1 | u2>>63
	u2 = u2<<1 | u1>>63
	u1 <<= 1

	// Add the squares on the diagonal.
	s0h, s0l := bits.Mul64(a0, a0)
	s1h, s1l := bits.Mul64(a1, a1)
	s2h, s2l := bits.Mul64(a2, a2)
	s3h, s3l := bits.Mul64(a3, a3)
	s4h, s4l := bits.Mul64(a4, a4)
	s5h, s5l := bits.Mul64(a5, a5)

	t[0] = s0l
	t[1], c = bits.Add64(u1, s0h, 0)
	t[2], c = bits.Add64(u2, s1l, c)
	t[3], c = bits.Add64(u3, s1h, c)
	t[4], c = bits.Add64(u4, s2l, c)
	t[5], c = bits.Add64(u5, s2h, c)
	t[6], c = bits.Add64(u6, s3l, c)
	t[7], c = bits.Add64(u7, s3h, c)
	t[8], c = bits.Add64(u8, s4l, c)
	t[9], c = bits.Add64(u9, s4h, c)
	t[10], c = bits.Add64(u10, s5l, c)
	t[11], _ = bits.Add64(u11, s5h, c)
}

// fieldSqr sets r = a^2 mod p, weakly reduced. It is sqr6 followed by reduce,
// written as one function so that the twelve product words stay in registers
// instead of going through memory between the two steps.
func fieldSqr(r, a *[6]uint64) {
	a0, a1, a2, a3, a4, a5 := a[0], a[1], a[2], a[3], a[4], a[5]

	var d uint64

	// Row 0: a0 * (a1..a5) lands in words 1..6.
	h1, l1 := bits.Mul64(a0, a1)
	h2, l2 := bits.Mul64(a0, a2)
	h3, l3 := bits.Mul64(a0, a3)
	h4, l4 := bits.Mul64(a0, a4)
	h5, l5 := bits.Mul64(a0, a5)
	u1 := l1
	u2, c := bits.Add64(l2, h1, 0)
	u3, c := bits.Add64(l3, h2, c)
	u4, c := bits.Add64(l4, h3, c)
	u5, c := bits.Add64(l5, h4, c)
	u6 := h5 + c

	// Row 1: a1 * (a2..a5) lands in words 3..7.
	h2, l2 = bits.Mul64(a1, a2)
	h3, l3 = bits.Mul64(a1, a3)
	h4, l4 = bits.Mul64(a1, a4)
	h5, l5 = bits.Mul64(a1, a5)
	u3, c = bits.Add64(u3, l2, 0)
	u4, c = bits.Add64(u4, l3, c)
	u5, c = bits.Add64(u5, l4, c)
	u6, c = bits.Add64(u6, l5, c)
	u4, d = bits.Add64(u4, h2, 0)
	u5, d = bits.Add64(u5, h3, d)
	u6, d = bits.Add64(u6, h4, d)
	u7 := h5 + c + d

	// Row 2: a2 * (a3..a5) lands in words 5..8.
	h3, l3 = bits.Mul64(a2, a3)
	h4, l4 = bits.Mul64(a2, a4)
	h5, l5 = bits.Mul64(a2, a5)
	u5, c = bits.Add64(u5, l3, 0)
	u6, c = bits.Add64(u6, l4, c)
	u7, c = bits.Add64(u7, l5, c)
	u6, d = bits.Add64(u6, h3, 0)
	u7, d = bits.Add64(u7, h4, d)
	u8 := h5 + c + d

	// Row 3: a3 * (a4, a5) lands in words 7..9.
	h4, l4 = bits.Mul64(a3, a4)
	h5, l5 = bits.Mul64(a3, a5)
	u7, c = bits.Add64(u7, l4, 0)
	u8, c = bits.Add64(u8, l5, c)
	u8, d = bits.Add64(u8, h4, 0)
	u9 := h5 + c + d

	// Row 4: a4 * a5 lands in words 9..10.
	h5, l5 = bits.Mul64(a4, a5)
	u9, c = bits.Add64(u9, l5, 0)
	u10 := h5 + c

	// Double the cross terms. Shifts keep the eleven words independent of
	// each other, where an add chain would put a carry through all of them.
	u11 := u10 >> 63
	u10 = u10<<1 | u9>>63
	u9 = u9<<1 | u8>>63
	u8 = u8<<1 | u7>>63
	u7 = u7<<1 | u6>>63
	u6 = u6<<1 | u5>>63
	u5 = u5<<1 | u4>>63
	u4 = u4<<1 | u3>>63
	u3 = u3<<1 | u2>>63
	u2 = u2<<1 | u1>>63
	u1 <<= 1

	// Add the squares on the diagonal.
	s0h, s0l := bits.Mul64(a0, a0)
	s1h, s1l := bits.Mul64(a1, a1)
	s2h, s2l := bits.Mul64(a2, a2)
	s3h, s3l := bits.Mul64(a3, a3)
	s4h, s4l := bits.Mul64(a4, a4)
	s5h, s5l := bits.Mul64(a5, a5)

	p0 := s0l
	p1, c := bits.Add64(u1, s0h, 0)
	p2, c := bits.Add64(u2, s1l, c)
	p3, c := bits.Add64(u3, s1h, c)
	p4, c := bits.Add64(u4, s2l, c)
	p5, c := bits.Add64(u5, s2h, c)
	p6, c := bits.Add64(u6, s3l, c)
	p7, c := bits.Add64(u7, s3h, c)
	p8, c := bits.Add64(u8, s4l, c)
	p9, c := bits.Add64(u9, s4h, c)
	p10, c := bits.Add64(u10, s5l, c)
	p11, _ := bits.Add64(u11, s5h, c)

	// Fold the high half down: r = lo + fieldC*hi, again as two carry
	// chains. Each high word of a product by fieldC is below 2^28, so the
	// overflow is below 2^29 and one more single-word fold finishes.
	h0, l0 := bits.Mul64(p6, fieldC)
	h1, l1 = bits.Mul64(p7, fieldC)
	h2, l2 = bits.Mul64(p8, fieldC)
	h3, l3 = bits.Mul64(p9, fieldC)
	h4, l4 = bits.Mul64(p10, fieldC)
	h5, l5 = bits.Mul64(p11, fieldC)

	p0, c = bits.Add64(p0, l0, 0)
	p1, c = bits.Add64(p1, l1, c)
	p2, c = bits.Add64(p2, l2, c)
	p3, c = bits.Add64(p3, l3, c)
	p4, c = bits.Add64(p4, l4, c)
	p5, c = bits.Add64(p5, l5, c)

	p1, d = bits.Add64(p1, h0, 0)
	p2, d = bits.Add64(p2, h1, d)
	p3, d = bits.Add64(p3, h2, d)
	p4, d = bits.Add64(p4, h3, d)
	p5, d = bits.Add64(p5, h4, d)
	c += h5 + d

	p0, c = bits.Add64(p0, c*fieldC, 0)
	p1, c = bits.Add64(p1, 0, c)
	p2, c = bits.Add64(p2, 0, c)
	p3, c = bits.Add64(p3, 0, c)
	p4, c = bits.Add64(p4, 0, c)
	p5, c = bits.Add64(p5, 0, c)

	// A carry here means the sum wrapped past 2^384, which leaves a value
	// below the amount just added. Adding fieldC once more cannot carry.
	p0 += c * fieldC

	r[0], r[1], r[2], r[3], r[4], r[5] = p0, p1, p2, p3, p4, p5
}

// reduce sets r to a weakly reduced representative of the 768-bit value t.
func reduce(r *[6]uint64, t *[12]uint64) {
	// First fold: r = lo + fieldC*hi. The low and high words of the six
	// products go in as two carry chains, as in mul6.
	h0, l0 := bits.Mul64(t[6], fieldC)
	h1, l1 := bits.Mul64(t[7], fieldC)
	h2, l2 := bits.Mul64(t[8], fieldC)
	h3, l3 := bits.Mul64(t[9], fieldC)
	h4, l4 := bits.Mul64(t[10], fieldC)
	h5, l5 := bits.Mul64(t[11], fieldC)

	var c, d uint64
	r0, c := bits.Add64(t[0], l0, 0)
	r1, c := bits.Add64(t[1], l1, c)
	r2, c := bits.Add64(t[2], l2, c)
	r3, c := bits.Add64(t[3], l3, c)
	r4, c := bits.Add64(t[4], l4, c)
	r5, c := bits.Add64(t[5], l5, c)

	r1, d = bits.Add64(r1, h0, 0)
	r2, d = bits.Add64(r2, h1, d)
	r3, d = bits.Add64(r3, h2, d)
	r4, d = bits.Add64(r4, h3, d)
	r5, d = bits.Add64(r5, h4, d)
	r[0], r[1], r[2], r[3], r[4], r[5] = r0, r1, r2, r3, r4, r5

	// Each high word is below 2^28, so the overflow is below 2^29.
	c += h5 + d

	// Second fold: c is below 2^29, so c*fieldC fits in one word.
	foldCarry(r, c)
}

// foldCarry adds c*2^384 to r modulo p. It needs (c+1)*fieldC to be at most
// 2^64: the product c*fieldC has to fit a word, and the last step below needs
// room for one more fieldC. reduce passes a c below 2^29, and MulInt passes at
// most k-1 for a k with k*fieldC at most 2^64. The Lean proof of this
// function (lean/K384/Limbs/Field.lean) uses this bound.
func foldCarry(r *[6]uint64, c uint64) {
	var cc uint64
	r[0], cc = bits.Add64(r[0], c*fieldC, 0)
	r[1], cc = bits.Add64(r[1], 0, cc)
	r[2], cc = bits.Add64(r[2], 0, cc)
	r[3], cc = bits.Add64(r[3], 0, cc)
	r[4], cc = bits.Add64(r[4], 0, cc)
	r[5], cc = bits.Add64(r[5], 0, cc)

	// A carry here means the sum wrapped past 2^384, which leaves a low
	// limb below c*fieldC. Adding fieldC once more cannot carry again.
	r[0] += cc * fieldC
}

// Mul sets f = a*b and returns f.
func (f *FieldVal) Mul(a, b *FieldVal) *FieldVal {
	// Fusing the product and the reduction, as fieldSqr does, was measured
	// slower here: the full product needs more live words than there are
	// registers.
	var t [12]uint64
	mul6(&t, &a.n, &b.n)
	reduce(&f.n, &t)

	return f
}

// Square sets f = a^2 and returns f.
func (f *FieldVal) Square(a *FieldVal) *FieldVal {
	fieldSqr(&f.n, &a.n)

	return f
}

// squareN sets f = a^(2^k) and returns f.
func (f *FieldVal) squareN(a *FieldVal, k int) *FieldVal {
	f.Square(a)
	for i := 1; i < k; i++ {
		f.Square(f)
	}

	return f
}

// Add sets f = a + b and returns f.
func (f *FieldVal) Add(a, b *FieldVal) *FieldVal {
	var c uint64
	f.n[0], c = bits.Add64(a.n[0], b.n[0], 0)
	f.n[1], c = bits.Add64(a.n[1], b.n[1], c)
	f.n[2], c = bits.Add64(a.n[2], b.n[2], c)
	f.n[3], c = bits.Add64(a.n[3], b.n[3], c)
	f.n[4], c = bits.Add64(a.n[4], b.n[4], c)
	f.n[5], c = bits.Add64(a.n[5], b.n[5], c)

	// This is foldCarry written out, since the call is not inlined and
	// addition is common enough for the call to show in profiles.
	f.n[0], c = bits.Add64(f.n[0], c*fieldC, 0)
	f.n[1], c = bits.Add64(f.n[1], 0, c)
	f.n[2], c = bits.Add64(f.n[2], 0, c)
	f.n[3], c = bits.Add64(f.n[3], 0, c)
	f.n[4], c = bits.Add64(f.n[4], 0, c)
	f.n[5], c = bits.Add64(f.n[5], 0, c)
	f.n[0] += c * fieldC

	return f
}

// Sub sets f = a - b and returns f.
func (f *FieldVal) Sub(a, b *FieldVal) *FieldVal {
	var bw uint64
	f.n[0], bw = bits.Sub64(a.n[0], b.n[0], 0)
	f.n[1], bw = bits.Sub64(a.n[1], b.n[1], bw)
	f.n[2], bw = bits.Sub64(a.n[2], b.n[2], bw)
	f.n[3], bw = bits.Sub64(a.n[3], b.n[3], bw)
	f.n[4], bw = bits.Sub64(a.n[4], b.n[4], bw)
	f.n[5], bw = bits.Sub64(a.n[5], b.n[5], bw)

	// A borrow means the limbs hold a - b + 2^384, which is fieldC too
	// large modulo p.
	f.n[0], bw = bits.Sub64(f.n[0], bw*fieldC, 0)
	f.n[1], bw = bits.Sub64(f.n[1], 0, bw)
	f.n[2], bw = bits.Sub64(f.n[2], 0, bw)
	f.n[3], bw = bits.Sub64(f.n[3], 0, bw)
	f.n[4], bw = bits.Sub64(f.n[4], 0, bw)
	f.n[5], bw = bits.Sub64(f.n[5], 0, bw)

	// A second borrow leaves a value within fieldC of 2^384, so taking
	// fieldC off the low limb cannot borrow again.
	f.n[0] -= bw * fieldC

	return f
}

// Negate sets f = -a and returns f.
func (f *FieldVal) Negate(a *FieldVal) *FieldVal {
	var zero FieldVal
	return f.Sub(&zero, a)
}

// MulInt sets f = a*k for a small k and returns f. The product k*fieldC must
// be at most 2^64, which holds for every k up to 2^36.
func (f *FieldVal) MulInt(a *FieldVal, k uint64) *FieldVal {
	var c uint64
	c, f.n[0] = bits.Mul64(a.n[0], k)
	c, f.n[1] = mulAdd(a.n[1], k, 0, c)
	c, f.n[2] = mulAdd(a.n[2], k, 0, c)
	c, f.n[3] = mulAdd(a.n[3], k, 0, c)
	c, f.n[4] = mulAdd(a.n[4], k, 0, c)
	c, f.n[5] = mulAdd(a.n[5], k, 0, c)
	foldCarry(&f.n, c)

	return f
}

// Double sets f = 2a and returns f.
func (f *FieldVal) Double(a *FieldVal) *FieldVal {
	return f.Add(a, a)
}

// Normalize brings f into the canonical range [0, p) and returns f.
func (f *FieldVal) Normalize() *FieldVal {
	// f >= p exactly when f + fieldC carries out of 2^384, and then the
	// low limbs of that sum are f - p.
	var t [6]uint64
	var c uint64
	t[0], c = bits.Add64(f.n[0], fieldC, 0)
	t[1], c = bits.Add64(f.n[1], 0, c)
	t[2], c = bits.Add64(f.n[2], 0, c)
	t[3], c = bits.Add64(f.n[3], 0, c)
	t[4], c = bits.Add64(f.n[4], 0, c)
	t[5], c = bits.Add64(f.n[5], 0, c)

	mask := -c
	for i := range f.n {
		f.n[i] ^= mask & (f.n[i] ^ t[i])
	}

	return f
}

// IsZero reports whether f is zero modulo p.
func (f *FieldVal) IsZero() bool {
	t := *f
	t.Normalize()

	return t.n[0]|t.n[1]|t.n[2]|t.n[3]|t.n[4]|t.n[5] == 0
}

// Equal reports whether f and a are equal modulo p.
func (f *FieldVal) Equal(a *FieldVal) bool {
	var t FieldVal
	return t.Sub(f, a).IsZero()
}

// IsOdd reports whether the canonical representative of f is odd.
func (f *FieldVal) IsOdd() bool {
	t := *f
	t.Normalize()

	return t.n[0]&1 == 1
}

// SetInt sets f to a small integer and returns f.
func (f *FieldVal) SetInt(v uint64) *FieldVal {
	f.n = [6]uint64{v}
	return f
}

// SetBytes sets f to the 48-byte big-endian integer b, reduced modulo p, and
// returns f. It reports whether b was already below p.
func (f *FieldVal) SetBytes(b *[48]byte) (*FieldVal, bool) {
	for i := 0; i < 6; i++ {
		f.n[i] = binary.BigEndian.Uint64(b[40-8*i:])
	}
	before := f.n
	f.Normalize()

	return f, before == f.n
}

// Bytes returns the canonical 48-byte big-endian encoding of f.
func (f *FieldVal) Bytes() [48]byte {
	t := *f
	t.Normalize()

	var b [48]byte
	for i := 0; i < 6; i++ {
		binary.BigEndian.PutUint64(b[40-8*i:], t.n[i])
	}

	return b
}

// pow2_356m1 sets f = a^(2^356 - 1), the run of one bits that leads both the
// inversion and the square root exponents. The chain builds runs of 1, 2, 3,
// 6, 12, 24, 48, 96 and 192 ones and joins 192+96+48+12+6+2 = 356.
func (f *FieldVal) pow2_356m1(a *FieldVal) *FieldVal {
	var x2, x3, x6, x12, x24, x48, x96, x192, t FieldVal

	x2.Square(a).Mul(&x2, a)
	x3.Square(&x2).Mul(&x3, a)
	x6.squareN(&x3, 3).Mul(&x6, &x3)
	x12.squareN(&x6, 6).Mul(&x12, &x6)
	x24.squareN(&x12, 12).Mul(&x24, &x12)
	x48.squareN(&x24, 24).Mul(&x48, &x24)
	x96.squareN(&x48, 48).Mul(&x96, &x48)
	x192.squareN(&x96, 96).Mul(&x192, &x96)

	t.squareN(&x192, 96).Mul(&t, &x96)
	t.squareN(&t, 48).Mul(&t, &x48)
	t.squareN(&t, 12).Mul(&t, &x12)
	t.squareN(&t, 6).Mul(&t, &x6)
	t.squareN(&t, 2).Mul(&t, &x2)
	*f = t

	return f
}

// powTail sets f = f^(2^nbits) * a^tail by square-and-multiply over the low
// bits of a public exponent.
func (f *FieldVal) powTail(a *FieldVal, tail uint32, nbits int) *FieldVal {
	for i := nbits - 1; i >= 0; i-- {
		f.Square(f)
		if tail>>uint(i)&1 == 1 {
			f.Mul(f, a)
		}
	}

	return f
}

// Inverse sets f = 1/a and returns f, with a sequence of operations that
// doesn't depend on a. It uses the constant-time safegcd in modinv.go. The
// inverse of zero is zero.
func (f *FieldVal) Inverse(a *FieldVal) *FieldVal {
	t := *a
	t.Normalize()
	modInv(&t.n, &fieldModInfo)
	*f = t

	return f
}

// inverseFermat sets f = 1/a and returns f, using Fermat's little theorem.
// The exponent is p - 2 = (2^356 - 1)*2^28 + 0x29506fd. It is kept as an
// independent check on the safegcd inverses.
func (f *FieldVal) inverseFermat(a *FieldVal) *FieldVal {
	base := *a
	return f.pow2_356m1(&base).powTail(&base, 0x29506fd, 28)
}

// Sqrt sets f to a square root of a and returns f. It reports false, leaving
// f unspecified, when a is not a square. Since p = 3 mod 4, the candidate
// root is a^((p+1)/4), and (p+1)/4 = (2^356 - 1)*2^26 + 0xa541c0.
func (f *FieldVal) Sqrt(a *FieldVal) (*FieldVal, bool) {
	base := *a
	f.pow2_356m1(&base).powTail(&base, 0xa541c0, 26)

	var chk FieldVal
	return f, chk.Square(f).Equal(&base)
}
