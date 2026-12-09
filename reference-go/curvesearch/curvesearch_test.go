package curvesearch

import (
	"math/big"
	"testing"
)

func mustHex(t *testing.T, s string) *big.Int {
	t.Helper()

	v, ok := new(big.Int).SetString(s, 16)
	if !ok {
		t.Fatalf("bad hex %q", s)
	}

	return v
}

// TestSecp256k1 checks that the CM order computation and the GLV derivation
// reproduce the published secp256k1 constants, which this package never
// hardcodes.
func TestSecp256k1(t *testing.T) {
	p := mustHex(t, "fffffffffffffffffffffffffffffffffffffffffffffffffffff"+
		"ffefffffc2f")
	n := mustHex(t, "fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25"+
		"e8cd0364141")
	beta := mustHex(t, "7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1"+
		"396c28719501ee")
	lambda := mustHex(t, "5363ad4cc05c30e0a5261c028812645a122e22ea20816678"+
		"df02967c1b23bd72")

	orders, err := SixOrders(p)
	if err != nil {
		t.Fatal(err)
	}

	cv := &Curve{P: p, B: big.NewInt(7)}
	if got := cv.Order(orders); got == nil || got.Cmp(n) != 0 {
		t.Fatalf("order = %x, want %x", got, n)
	}

	// The standard generator is not the smallest-x point, so use it.
	gx := mustHex(t, "79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2"+
		"815b16f81798")
	gy := mustHex(t, "483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47"+
		"d08ffb10d4b8")
	g := Point{gx, gy, big.NewInt(1)}
	if !cv.Mul(n, g).IsInfinity() {
		t.Fatal("n*G is not the identity")
	}

	glv, err := cv.DeriveGLV(n, g)
	if err != nil {
		t.Fatal(err)
	}
	if glv.Beta.Cmp(beta) != 0 || glv.Lambda.Cmp(lambda) != 0 {
		t.Fatalf("beta, lambda = %x, %x", glv.Beta, glv.Lambda)
	}

	bits, err := glv.Check(cv, n, g)
	if err != nil {
		t.Fatal(err)
	}
	if bits != 128 {
		t.Fatalf("split bound = 2^%d, want 2^128", bits)
	}
}

// TestSixOrdersCoverEveryTwist checks on a small field, by counting points
// directly, that every curve y^2 = x^3 + b has one of the six CM orders and
// that all six occur.
func TestSixOrdersCoverEveryTwist(t *testing.T) {
	for _, pv := range []int64{1009, 2011, 4099} {
		p := big.NewInt(pv)
		orders, err := SixOrders(p)
		if err != nil {
			t.Fatal(err)
		}

		// squares[v] is the number of y with y^2 = v.
		squares := make([]int64, pv)
		for y := int64(0); y < pv; y++ {
			squares[y*y%pv]++
		}

		seen := make(map[int64]bool)
		for b := int64(1); b < pv; b++ {
			count := int64(1)
			for x := int64(0); x < pv; x++ {
				count += squares[(x*x%pv*x+b)%pv]
			}

			found := false
			for _, o := range orders {
				found = found || o.Int64() == count
			}
			if !found {
				t.Fatalf("p=%d b=%d: order %d not among %v",
					pv, b, count, orders)
			}
			seen[count] = true

			cv := &Curve{P: p, B: big.NewInt(b)}
			got := cv.Order(orders)
			if got != nil && got.Int64() != count {
				t.Fatalf("p=%d b=%d: Order = %d, want %d",
					pv, b, got, count)
			}
		}
		if len(seen) != 6 {
			t.Fatalf("p=%d: saw %d distinct orders", pv, len(seen))
		}
	}
}

// TestIsPrimitiveRoot checks the order test against small cases, including
// the ways a factor list can be wrong.
func TestIsPrimitiveRoot(t *testing.T) {
	ints := func(vs ...int64) []*big.Int {
		out := make([]*big.Int, len(vs))
		for i, v := range vs {
			out[i] = new(big.Int).SetInt64(v)
		}

		return out
	}

	for _, tc := range []struct {
		g, m   int64
		primes []int64
		want   bool
	}{
		// 3 generates the units modulo 7, and 2 has order 3.
		{3, 7, []int64{2, 3}, true},
		{2, 7, []int64{2, 3}, false},
		// A list that misses a prime, holds a composite, or holds a
		// prime that doesn't divide m - 1 is rejected.
		{3, 7, []int64{2}, false},
		{3, 7, []int64{6}, false},
		{3, 7, []int64{2, 3, 5}, false},
		// 2 generates the units modulo 101 = 2^2 * 5^2 + 1.
		{2, 101, []int64{2, 5}, true},
		{10, 101, []int64{2, 5}, false},
	} {
		got := IsPrimitiveRoot(
			ints(tc.g)[0], ints(tc.m)[0], ints(tc.primes...),
		)
		if got != tc.want {
			t.Errorf("IsPrimitiveRoot(%d, %d, %v) = %v, want %v",
				tc.g, tc.m, tc.primes, got, tc.want)
		}
	}
}
