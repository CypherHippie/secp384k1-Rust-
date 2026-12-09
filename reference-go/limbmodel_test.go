package secp384k1

import (
	"math/rand"
	"os"
	"testing"

	"github.com/roasbeef/secp384k1/limbmodel"
)

// modelImpls maps each extracted operation to the compiled function it was
// extracted from, as a function from input words to output words.
var modelImpls = map[string]func(in []uint64) []uint64{
	"mul6": func(in []uint64) []uint64 {
		var (
			a, b [6]uint64
			t    [12]uint64
		)
		copy(a[:], in[:6])
		copy(b[:], in[6:])
		mul6(&t, &a, &b)
		return t[:]
	},
	"sqr6": func(in []uint64) []uint64 {
		var (
			a [6]uint64
			t [12]uint64
		)
		copy(a[:], in)
		sqr6(&t, &a)
		return t[:]
	},
	"foldCarry": func(in []uint64) []uint64 {
		var r [6]uint64
		copy(r[:], in[:6])
		foldCarry(&r, in[6])
		return r[:]
	},
	"reduce": func(in []uint64) []uint64 {
		var (
			r [6]uint64
			t [12]uint64
		)
		copy(t[:], in)
		reduce(&r, &t)
		return r[:]
	},
	"addD": func(in []uint64) []uint64 {
		var r, a [6]uint64
		copy(a[:], in[:6])
		c := addD(&r, &a, in[6])
		return append(r[:], c)
	},
	"scalarReduceOnce": func(in []uint64) []uint64 {
		var s Scalar
		copy(s.n[:], in[:6])
		s.reduceOnce(in[6])
		return s.n[:]
	},
	"scalarReduceWide": func(in []uint64) []uint64 {
		var (
			s Scalar
			t [12]uint64
		)
		copy(t[:], in)
		s.reduceWide(&t)
		return s.n[:]
	},
	"fieldMul": func(in []uint64) []uint64 {
		var a, b, f FieldVal
		copy(a.n[:], in[:6])
		copy(b.n[:], in[6:])
		return f.Mul(&a, &b).n[:]
	},
	"fieldSqr": func(in []uint64) []uint64 {
		var a, f FieldVal
		copy(a.n[:], in)
		return f.Square(&a).n[:]
	},
	"fieldAdd": func(in []uint64) []uint64 {
		var a, b, f FieldVal
		copy(a.n[:], in[:6])
		copy(b.n[:], in[6:])
		return f.Add(&a, &b).n[:]
	},
	"fieldSub": func(in []uint64) []uint64 {
		var a, b, f FieldVal
		copy(a.n[:], in[:6])
		copy(b.n[:], in[6:])
		return f.Sub(&a, &b).n[:]
	},
	"fieldNeg": func(in []uint64) []uint64 {
		var a, f FieldVal
		copy(a.n[:], in)
		return f.Negate(&a).n[:]
	},
	"fieldMulInt": func(in []uint64) []uint64 {
		var a, f FieldVal
		copy(a.n[:], in[:6])
		return f.MulInt(&a, in[6]).n[:]
	},
	"fieldNormalize": func(in []uint64) []uint64 {
		var f FieldVal
		copy(f.n[:], in)
		return f.Normalize().n[:]
	},
	"scalarMul": func(in []uint64) []uint64 {
		var a, b, s Scalar
		copy(a.n[:], in[:6])
		copy(b.n[:], in[6:])
		return s.Mul(&a, &b).n[:]
	},
	"scalarSqr": func(in []uint64) []uint64 {
		var a, s Scalar
		copy(a.n[:], in)
		return s.Square(&a).n[:]
	},
	"scalarAdd": func(in []uint64) []uint64 {
		var a, b, s Scalar
		copy(a.n[:], in[:6])
		copy(b.n[:], in[6:])
		return s.Add(&a, &b).n[:]
	},
	"scalarNeg": func(in []uint64) []uint64 {
		var a, s Scalar
		copy(a.n[:], in)
		return s.Negate(&a).n[:]
	},
	"scalarSub": func(in []uint64) []uint64 {
		var a, b, s Scalar
		copy(a.n[:], in[:6])
		copy(b.n[:], in[6:])
		return s.Sub(&a, &b).n[:]
	},
}

// modelWord draws an input word. Half the draws are words that sit on a
// carry or borrow boundary, which uniform words almost never reach.
func modelWord(rng *rand.Rand) uint64 {
	edges := []uint64{
		0, 1, 2, 1 << 63, 1<<63 - 1, ^uint64(0), ^uint64(0) - 1,
		fieldC, ^uint64(0) - fieldC, ^uint64(0) - fieldC + 1,
		scalarN[0], scalarN[1], scalarN[2], scalarN[3],
		scalarN[0] - 1, scalarD[0], scalarD[1], scalarD[2],
	}
	if rng.Intn(2) == 0 {
		return edges[rng.Intn(len(edges))]
	}

	return rng.Uint64()
}

// TestLimbModel checks the Lean model of each limb operation against the
// compiled Go function it was extracted from. The model is evaluated with the
// definitions of the Lean primitives over unbounded integers, so agreement
// covers both the extraction and the primitives.
func TestLimbModel(t *testing.T) {
	fs, err := limbmodel.ExtractAll(".")
	if err != nil {
		t.Fatal(err)
	}
	if len(fs) != len(modelImpls) {
		t.Fatalf("extracted %d functions, have %d implementations",
			len(fs), len(modelImpls))
	}

	rng := rand.New(rand.NewSource(1))
	for _, f := range fs {
		impl, ok := modelImpls[f.Name]
		if !ok {
			t.Fatalf("no implementation for %s", f.Name)
		}

		for i := 0; i < 5000; i++ {
			in := make([]uint64, len(f.Inputs))
			for j := range in {
				in[j] = modelWord(rng)
			}

			want := impl(in)
			got := f.Eval(in)
			if len(got) != len(want) {
				t.Fatalf("%s: %d outputs, want %d", f.Name,
					len(got), len(want))
			}
			for j := range got {
				if got[j] != want[j] {
					t.Fatalf("%s(%x): word %d is %x, want %x",
						f.Name, in, j, got[j], want[j])
				}
			}
		}
	}
}

// TestLimbModelLeanCurrent checks that the Lean file the proofs are about is
// what the extractor produces from the Go source as it stands. A change to
// field.go or scalar.go that alters an extracted function fails here until
// the file is regenerated with "k384 limbs", and the proofs then have to be
// checked again.
func TestLimbModelLeanCurrent(t *testing.T) {
	fs, err := limbmodel.ExtractAll(".")
	if err != nil {
		t.Fatal(err)
	}

	have, err := os.ReadFile("../lean/K384/Limbs/Gen.lean")
	if err != nil {
		t.Fatal(err)
	}
	if string(have) != limbmodel.LeanFile(fs) {
		t.Fatal("../lean/K384/Limbs/Gen.lean is stale: run " +
			"go run ./cmd/k384 limbs > ../lean/K384/Limbs/Gen.lean")
	}
}
