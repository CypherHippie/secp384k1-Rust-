package secp384k1

// This file holds the secret-handling path: a fixed-base multiplication whose
// sequence of field operations and memory accesses doesn't depend on the
// scalar. It is built from three pieces, each of which removes a class of
// secret-dependent behaviour instead of patching around it:
//
//   - Complete addition formulas (Renes, Costello and Batina, 2016). One
//     formula covers every pair of inputs, the identity and doubling
//     included, so there are no special cases to branch on.
//   - Table lookups that read every entry and keep one by masking.
//   - Field and scalar arithmetic that is already branch-free, including
//     the fixed-length safegcd inverse in modinv.go.
//
// Go makes no promise that the compiler keeps this code branch-free, and
// nobody has measured it for leaks. Treat it as written to be constant time,
// not as verified to be.

// curveB3 is 3*b, the constant in the complete formulas.
const curveB3 = 3 * curveB

// projPoint is a point in homogeneous projective coordinates: (X : Y : Z)
// stands for the affine point (X/Z, Y/Z), and (0 : 1 : 0) is the identity.
type projPoint struct {
	x, y, z FieldVal
}

// ctEq returns an all-ones mask when a equals b and zero otherwise.
func ctEq(a, b uint64) uint64 {
	x := a ^ b
	return ((x | -x) >> 63) - 1
}

// fieldSelect sets f = a when mask is all ones and leaves it alone when mask
// is zero.
func (f *FieldVal) fieldSelect(a *FieldVal, mask uint64) {
	for i := range f.n {
		f.n[i] ^= mask & (f.n[i] ^ a.n[i])
	}
}

// condNegate negates s when mask is all ones.
func (s *Scalar) condNegate(mask uint64) {
	var neg Scalar
	neg.Negate(s)
	for i := range s.n {
		s.n[i] ^= mask & (s.n[i] ^ neg.n[i])
	}
}

// addMixedComplete sets p = p + q for an affine q that is not the identity.
// It is algorithm 8 of Renes-Costello-Batina, and is valid for every p,
// including the identity and p = q.
func (p *projPoint) addMixedComplete(q *AffinePoint) {
	var t0, t1, t2, t3, t4, x3, y3, z3 FieldVal

	t0.Mul(&p.x, &q.X)
	t1.Mul(&p.y, &q.Y)
	t3.Add(&q.X, &q.Y)
	t4.Add(&p.x, &p.y)
	t3.Mul(&t3, &t4)
	t4.Add(&t0, &t1)
	t3.Sub(&t3, &t4)
	t4.Mul(&q.Y, &p.z)
	t4.Add(&t4, &p.y)
	y3.Mul(&q.X, &p.z)
	y3.Add(&y3, &p.x)
	x3.Add(&t0, &t0)
	t0.Add(&x3, &t0)
	t2.MulInt(&p.z, curveB3)
	z3.Add(&t1, &t2)
	t1.Sub(&t1, &t2)
	y3.MulInt(&y3, curveB3)
	x3.Mul(&t4, &y3)
	t2.Mul(&t3, &t1)
	x3.Sub(&t2, &x3)
	y3.Mul(&y3, &t0)
	t1.Mul(&t1, &z3)
	y3.Add(&t1, &y3)
	t0.Mul(&t0, &t3)
	z3.Mul(&z3, &t4)
	z3.Add(&z3, &t0)

	p.x, p.y, p.z = x3, y3, z3
}

// scalarBaseMultCT returns k*G in affine coordinates without branching on k
// or indexing memory by it. It reports false when k is zero, in which case
// the result is the identity and has no affine form.
func scalarBaseMultCT(k *Scalar) (AffinePoint, bool) {
	genOnce.Do(initTables)

	var acc projPoint
	acc.y.SetInt(1)

	for i := range baseTable {
		d := k.n[i/16] >> (uint(i%16) * 4) & 0xf

		var entry AffinePoint
		baseLookup(&entry, &baseTable[i], d)

		// Add unconditionally, then keep the sum only for a nonzero
		// digit. For a zero digit the entry is (0, 0) and the sum is
		// thrown away.
		sum := acc
		sum.addMixedComplete(&entry)

		keep := ^ctEq(d, 0)
		acc.x.fieldSelect(&sum.x, keep)
		acc.y.fieldSelect(&sum.y, keep)
		acc.z.fieldSelect(&sum.z, keep)
	}

	// Z is zero exactly for the identity, and the constant-time inverse
	// maps zero to zero, so the conversion needs no branch either.
	var zi FieldVal
	zi.Inverse(&acc.z)

	var r AffinePoint
	r.X.Mul(&acc.x, &zi).Normalize()
	r.Y.Mul(&acc.y, &zi).Normalize()

	return r, !acc.z.IsZero()
}
