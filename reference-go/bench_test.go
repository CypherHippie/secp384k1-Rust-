package secp384k1

import (
	"crypto/elliptic"
	"math/big"
	"math/rand"
	"testing"
)

// benchInputs returns fixed pseudo-random operands.
func benchInputs() (FieldVal, FieldVal, Scalar, Scalar, AffinePoint) {
	rng := rand.New(rand.NewSource(99))
	f := fieldCases(rng, 2)
	s := scalarCases(rng, 3)
	n := len(s)

	pj := ScalarBaseMult(&s[n-3])

	return f[11], f[12], s[n-1], s[n-2], pj.Affine()
}

func BenchmarkFieldMul(b *testing.B) {
	x, y, _, _, _ := benchInputs()
	for i := 0; i < b.N; i++ {
		x.Mul(&x, &y)
	}
}

func BenchmarkFieldSquare(b *testing.B) {
	x, _, _, _, _ := benchInputs()
	for i := 0; i < b.N; i++ {
		x.Square(&x)
	}
}

func BenchmarkFieldAdd(b *testing.B) {
	x, y, _, _, _ := benchInputs()
	for i := 0; i < b.N; i++ {
		x.Add(&x, &y)
	}
}

func BenchmarkFieldInverse(b *testing.B) {
	x, _, _, _, _ := benchInputs()
	for i := 0; i < b.N; i++ {
		x.Inverse(&x)
	}
}

func BenchmarkFieldSqrt(b *testing.B) {
	x, _, _, _, _ := benchInputs()
	x.Square(&x)
	for i := 0; i < b.N; i++ {
		var r FieldVal
		r.Sqrt(&x)
	}
}

// BenchmarkFieldMulBig is the same multiplication with math/big, for scale.
func BenchmarkFieldMulBig(b *testing.B) {
	x, y, _, _, _ := benchInputs()
	xb, yb := fieldBig(&x), fieldBig(&y)
	r := new(big.Int)
	for i := 0; i < b.N; i++ {
		r.Mul(xb, yb)
		xb.Mod(r, bigP)
	}
}

func BenchmarkScalarMul(b *testing.B) {
	_, _, k, l, _ := benchInputs()
	for i := 0; i < b.N; i++ {
		k.Mul(&k, &l)
	}
}

func BenchmarkScalarInverse(b *testing.B) {
	_, _, k, _, _ := benchInputs()
	for i := 0; i < b.N; i++ {
		k.Inverse(&k)
	}
}

func BenchmarkSplitLambda(b *testing.B) {
	_, _, k, _, _ := benchInputs()
	for i := 0; i < b.N; i++ {
		splitLambda(&k)
	}
}

func BenchmarkPointDouble(b *testing.B) {
	_, _, k, _, _ := benchInputs()
	p := ScalarBaseMult(&k)
	for i := 0; i < b.N; i++ {
		p.Double(&p)
	}
}

func BenchmarkPointAddAffine(b *testing.B) {
	_, _, k, _, q := benchInputs()
	p := ScalarBaseMult(&k)
	for i := 0; i < b.N; i++ {
		p.AddAffine(&p, &q)
	}
}

func BenchmarkPointAdd(b *testing.B) {
	_, _, k, l, _ := benchInputs()
	p, q := ScalarBaseMult(&k), ScalarBaseMult(&l)
	for i := 0; i < b.N; i++ {
		p.Add(&p, &q)
	}
}

func BenchmarkScalarBaseMult(b *testing.B) {
	_, _, k, _, _ := benchInputs()
	for i := 0; i < b.N; i++ {
		ScalarBaseMult(&k)
	}
}

func BenchmarkScalarMult(b *testing.B) {
	_, _, k, _, p := benchInputs()
	for i := 0; i < b.N; i++ {
		ScalarMult(&k, &p)
	}
}

// BenchmarkScalarMultNoEndo is the same multiplication without the
// endomorphism split.
func BenchmarkScalarMultNoEndo(b *testing.B) {
	_, _, k, _, p := benchInputs()
	for i := 0; i < b.N; i++ {
		scalarMultPlain(&k, &p)
	}
}

// BenchmarkDoubleScalarMult is the verification workload a*P + b*G.
func BenchmarkDoubleScalarMult(b *testing.B) {
	_, _, k, l, p := benchInputs()
	for i := 0; i < b.N; i++ {
		DoubleScalarMult(&k, &p, &l)
	}
}

// BenchmarkScalarMultBig is the math/big double-and-add used by the search
// tool, for scale.
func BenchmarkScalarMultBig(b *testing.B) {
	_, _, k, _, p := benchInputs()
	kb, pb := scalarBig(&k), oraclePoint(&p)
	for i := 0; i < b.N; i++ {
		oracle.Mul(kb, pb)
	}
}

// The NIST P-384 benchmarks use the standard library's constant-time
// implementation. They show what the same field size costs on a curve with
// no endomorphism, and are not a like-for-like comparison: the code in this
// package runs in variable time.
func BenchmarkP384ScalarMult(b *testing.B) {
	_, _, k, _, _ := benchInputs()
	kb := k.Bytes()
	c := elliptic.P384()
	gx, gy := c.Params().Gx, c.Params().Gy
	x, y := c.ScalarMult(gx, gy, kb[:])
	for i := 0; i < b.N; i++ {
		c.ScalarMult(x, y, kb[:])
	}
}

func BenchmarkP384ScalarBaseMult(b *testing.B) {
	_, _, k, _, _ := benchInputs()
	kb := k.Bytes()
	c := elliptic.P384()
	for i := 0; i < b.N; i++ {
		c.ScalarBaseMult(kb[:])
	}
}
