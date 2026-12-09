package secp384k1

import (
	"math/big"
	"math/rand"
	"testing"
)

// TestInverse checks both safegcd inverses against math/big and against
// the Fermat inverses, over the edge cases and random values.
func TestInverse(t *testing.T) {
	rng := rand.New(rand.NewSource(11))

	for _, a := range fieldCases(rng, 2000) {
		var got, fermat, ct FieldVal
		got.InverseVar(&a)
		fermat.inverseFermat(&a)
		ct.Inverse(&a)

		v := new(big.Int).Mod(fieldBig(&a), bigP)
		want := new(big.Int)
		if v.Sign() != 0 {
			want.ModInverse(v, bigP)
		}
		checkField(t, "InverseVar", &got, want)
		checkField(t, "Inverse", &ct, want)
		if !got.Equal(&fermat) {
			t.Fatalf("safegcd and Fermat disagree for %x", v)
		}
	}

	// Small values and their negations make the divstep batches end
	// early or run long.
	for i := uint64(0); i < 2000; i++ {
		var a, got, ct FieldVal
		a.SetInt(i)
		if i%2 == 1 {
			a.Negate(&a)
		}
		got.InverseVar(&a)
		ct.Inverse(&a)

		v := new(big.Int).Mod(fieldBig(&a), bigP)
		want := new(big.Int)
		if v.Sign() != 0 {
			want.ModInverse(v, bigP)
		}
		checkField(t, "InverseVar small", &got, want)
		checkField(t, "Inverse small", &ct, want)
	}

	for _, a := range scalarCases(rng, 2000) {
		var got, fermat, ct Scalar
		got.InverseVar(&a)
		fermat.inverseFermat(&a)
		ct.Inverse(&a)

		want := new(big.Int)
		if v := scalarBig(&a); v.Sign() != 0 {
			want.ModInverse(v, bigN)
		}
		checkScalar(t, "InverseVar", &got, want)
		checkScalar(t, "Inverse", &ct, want)
		if !got.Equal(&fermat) {
			t.Fatalf("scalar safegcd and Fermat disagree")
		}
	}
}

// TestFieldSqrMatchesSqr6 pins the fused squaring to the split one. fieldSqr
// repeats the body of sqr6, so nothing else keeps the two in step.
func TestFieldSqrMatchesSqr6(t *testing.T) {
	rng := rand.New(rand.NewSource(71))
	for _, a := range fieldCases(rng, 5000) {
		var fused, split [6]uint64
		var wide [12]uint64
		fieldSqr(&fused, &a.n)
		sqr6(&wide, &a.n)
		reduce(&split, &wide)
		if fused != split {
			t.Fatalf("fieldSqr and sqr6 disagree for %x", fieldBig(&a))
		}
	}
}

func BenchmarkFieldInverseVar(b *testing.B) {
	x, _, _, _, _ := benchInputs()
	for i := 0; i < b.N; i++ {
		x.InverseVar(&x)
	}
}

func BenchmarkScalarInverseVar(b *testing.B) {
	_, _, k, _, _ := benchInputs()
	for i := 0; i < b.N; i++ {
		k.InverseVar(&k)
	}
}

func BenchmarkFieldInverseFermat(b *testing.B) {
	x, _, _, _, _ := benchInputs()
	for i := 0; i < b.N; i++ {
		x.inverseFermat(&x)
	}
}

func BenchmarkScalarInverseFermat(b *testing.B) {
	_, _, k, _, _ := benchInputs()
	for i := 0; i < b.N; i++ {
		k.inverseFermat(&k)
	}
}
