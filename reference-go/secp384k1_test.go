package secp384k1

import (
	"math/big"
	"math/rand"
	"testing"

	"github.com/roasbeef/secp384k1/curvesearch"
)

var (
	bigP = new(big.Int).Sub(
		new(big.Int).Lsh(big.NewInt(1), 384), big.NewInt(fieldC),
	)
	bigN, _ = new(big.Int).SetString("ffffffffffffffffffffffffffffffffffff"+
		"fffffffffffe267ad6b9071c17330362ea374cbd1d5136432c91592e0c71", 16)
	oracle = &curvesearch.Curve{P: bigP, B: big.NewInt(curveB)}
)

func limbsToBig(n []uint64) *big.Int {
	v := new(big.Int)
	for i := len(n) - 1; i >= 0; i-- {
		v.Lsh(v, 64).Or(v, new(big.Int).SetUint64(n[i]))
	}

	return v
}

func bigToLimbs(v *big.Int) (n [6]uint64) {
	t := new(big.Int).Set(v)
	mask := new(big.Int).SetUint64(^uint64(0))
	for i := range n {
		n[i] = new(big.Int).And(t, mask).Uint64()
		t.Rsh(t, 64)
	}

	return n
}

// fieldCases returns raw 384-bit values that stress the weak reduction: the
// values around p and 2^384, sparse and dense limb patterns, and random
// values.
func fieldCases(rng *rand.Rand, random int) []FieldVal {
	max := new(big.Int).Lsh(big.NewInt(1), 384)
	raw := []*big.Int{
		big.NewInt(0), big.NewInt(1), big.NewInt(2), big.NewInt(fieldC),
		new(big.Int).Sub(bigP, big.NewInt(1)), bigP,
		new(big.Int).Add(bigP, big.NewInt(1)),
		new(big.Int).Sub(max, big.NewInt(1)),
		new(big.Int).Sub(max, big.NewInt(2)),
		new(big.Int).Lsh(big.NewInt(1), 383),
		new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 192),
			big.NewInt(1)),
	}
	for i := 0; i < random; i++ {
		raw = append(raw, new(big.Int).Rand(rng, max))
	}

	// Limbs that are all zeros or all ones exercise the carry chains.
	for i := 0; i < random; i++ {
		var f FieldVal
		for j := range f.n {
			if rng.Intn(2) == 0 {
				f.n[j] = ^uint64(0)
			}
		}
		raw = append(raw, limbsToBig(f.n[:]))
	}

	out := make([]FieldVal, len(raw))
	for i, v := range raw {
		out[i].n = bigToLimbs(v)
	}

	return out
}

func fieldBig(f *FieldVal) *big.Int {
	return limbsToBig(f.n[:])
}

// checkField compares a result with the expected integer modulo p, and also
// checks that Normalize produces the canonical representative.
func checkField(t *testing.T, name string, got *FieldVal, want *big.Int) {
	t.Helper()

	want = new(big.Int).Mod(want, bigP)
	if g := new(big.Int).Mod(fieldBig(got), bigP); g.Cmp(want) != 0 {
		t.Fatalf("%s: got %x, want %x", name, g, want)
	}

	norm := *got
	norm.Normalize()
	if fieldBig(&norm).Cmp(want) != 0 {
		t.Fatalf("%s: Normalize gave %x, want %x", name,
			fieldBig(&norm), want)
	}
}

func TestFieldArithmetic(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	cases := fieldCases(rng, 40)

	for i := range cases {
		a := &cases[i]
		ab := fieldBig(a)

		var r FieldVal
		checkField(t, "square", r.Square(a), new(big.Int).Mul(ab, ab))
		checkField(t, "negate", r.Negate(a), new(big.Int).Neg(ab))
		checkField(t, "double", r.Double(a), new(big.Int).Lsh(ab, 1))
		for _, k := range []uint64{0, 1, 3, 8, 1<<36 - 1} {
			checkField(t, "mulint", r.MulInt(a, k), new(big.Int).Mul(
				ab, new(big.Int).SetUint64(k),
			))
		}

		wantInv := new(big.Int).ModInverse(ab, bigP)
		if wantInv == nil {
			wantInv = big.NewInt(0)
		}
		checkField(t, "inverse", r.Inverse(a), wantInv)

		bytes := a.Bytes()
		wantBytes := new(big.Int).Mod(ab, bigP).FillBytes(make([]byte, 48))
		if string(bytes[:]) != string(wantBytes) {
			t.Fatalf("bytes: got %x, want %x", bytes, wantBytes)
		}

		for j := range cases {
			b := &cases[j]
			bb := fieldBig(b)

			checkField(t, "mul", r.Mul(a, b), new(big.Int).Mul(ab, bb))
			checkField(t, "add", r.Add(a, b), new(big.Int).Add(ab, bb))
			checkField(t, "sub", r.Sub(a, b), new(big.Int).Sub(ab, bb))

			wantEq := new(big.Int).Mod(ab, bigP).Cmp(
				new(big.Int).Mod(bb, bigP)) == 0
			if a.Equal(b) != wantEq {
				t.Fatalf("equal(%x, %x) != %v", ab, bb, wantEq)
			}

			// Results must not depend on the output aliasing an input.
			x := *a
			checkField(t, "mul alias", x.Mul(&x, b),
				new(big.Int).Mul(ab, bb))
			x = *a
			checkField(t, "sub alias", x.Sub(b, &x),
				new(big.Int).Sub(bb, ab))
		}
	}
}

func TestFieldSqrt(t *testing.T) {
	rng := rand.New(rand.NewSource(2))
	squares := 0
	for _, a := range fieldCases(rng, 60) {
		ab := new(big.Int).Mod(fieldBig(&a), bigP)
		want := new(big.Int).ModSqrt(ab, bigP)

		var r FieldVal
		_, ok := r.Sqrt(&a)
		if ok != (want != nil) {
			t.Fatalf("sqrt(%x): ok = %v", ab, ok)
		}
		if ok {
			squares++
			checkField(t, "sqrt^2", r.Square(&r), ab)
		}
	}
	if squares < 20 {
		t.Fatalf("only %d squares tested", squares)
	}
}

func scalarCases(rng *rand.Rand, random int) []Scalar {
	raw := []*big.Int{
		big.NewInt(0), big.NewInt(1), big.NewInt(2),
		new(big.Int).Sub(bigN, big.NewInt(1)),
		new(big.Int).Sub(bigN, big.NewInt(2)),
		new(big.Int).Rsh(bigN, 1),
		new(big.Int).Add(new(big.Int).Rsh(bigN, 1), big.NewInt(1)),
		new(big.Int).Lsh(big.NewInt(1), 383),
		new(big.Int).Lsh(big.NewInt(1), 192),
		limbsToBig(endoLambda.n[:]),
	}
	for i := 0; i < random; i++ {
		raw = append(raw, new(big.Int).Rand(rng, bigN))
	}

	out := make([]Scalar, len(raw))
	for i, v := range raw {
		out[i].n = bigToLimbs(v)
	}

	return out
}

func scalarBig(s *Scalar) *big.Int {
	return limbsToBig(s.n[:])
}

func checkScalar(t *testing.T, name string, got *Scalar, want *big.Int) {
	t.Helper()

	want = new(big.Int).Mod(want, bigN)
	if scalarBig(got).Cmp(want) != 0 {
		t.Fatalf("%s: got %x, want %x", name, scalarBig(got), want)
	}
}

func TestScalarArithmetic(t *testing.T) {
	rng := rand.New(rand.NewSource(3))
	cases := scalarCases(rng, 40)

	for i := range cases {
		a := &cases[i]
		ab := scalarBig(a)

		var r Scalar
		checkScalar(t, "square", r.Square(a), new(big.Int).Mul(ab, ab))
		checkScalar(t, "negate", r.Negate(a), new(big.Int).Neg(ab))

		wantInv := new(big.Int).ModInverse(ab, bigN)
		if wantInv == nil {
			wantInv = big.NewInt(0)
		}
		checkScalar(t, "inverse", r.Inverse(a), wantInv)

		half := new(big.Int).Rsh(bigN, 1)
		if a.IsHigh() != (ab.Cmp(half) > 0) {
			t.Fatalf("IsHigh(%x) is wrong", ab)
		}

		for j := range cases {
			b := &cases[j]
			bb := scalarBig(b)

			checkScalar(t, "mul", r.Mul(a, b), new(big.Int).Mul(ab, bb))
			checkScalar(t, "add", r.Add(a, b), new(big.Int).Add(ab, bb))
			checkScalar(t, "sub", r.Sub(a, b), new(big.Int).Sub(ab, bb))
		}
	}
}

// TestScalarReduceWide feeds the reduction 768-bit inputs that a product of
// two reduced scalars cannot reach, including the all-ones value.
func TestScalarReduceWide(t *testing.T) {
	rng := rand.New(rand.NewSource(4))
	for i := 0; i < 2000; i++ {
		var w [12]uint64
		for j := range w {
			switch rng.Intn(4) {
			case 0:
				w[j] = ^uint64(0)
			case 1:
			default:
				w[j] = rng.Uint64()
			}
		}
		if i == 0 {
			for j := range w {
				w[j] = ^uint64(0)
			}
		}

		var s Scalar
		s.reduceWide(&w)
		checkScalar(t, "reduceWide", &s, limbsToBig(w[:]))
	}

	// Every pattern of all-zero and all-one limbs, which covers the
	// largest carries each folding round can see.
	for pattern := 0; pattern < 1<<12; pattern++ {
		var w [12]uint64
		for j := range w {
			if pattern>>uint(j)&1 == 1 {
				w[j] = ^uint64(0)
			}
		}

		var s Scalar
		s.reduceWide(&w)
		checkScalar(t, "reduceWide pattern", &s, limbsToBig(w[:]))
	}
}

func TestSetBytes(t *testing.T) {
	for _, v := range []*big.Int{
		big.NewInt(0), new(big.Int).Sub(bigN, big.NewInt(1)), bigN,
		new(big.Int).Sub(bigP, big.NewInt(1)), bigP,
		new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 384),
			big.NewInt(1)),
	} {
		var b [48]byte
		v.FillBytes(b[:])

		var s Scalar
		_, ok := s.SetBytes(&b)
		checkScalar(t, "scalar SetBytes", &s, v)
		if ok != (v.Cmp(bigN) < 0) {
			t.Fatalf("scalar SetBytes(%x): ok = %v", v, ok)
		}
		if out := s.Bytes(); ok && out != b {
			t.Fatalf("scalar round trip of %x failed", v)
		}

		var f FieldVal
		_, ok = f.SetBytes(&b)
		checkField(t, "field SetBytes", &f, v)
		if ok != (v.Cmp(bigP) < 0) {
			t.Fatalf("field SetBytes(%x): ok = %v", v, ok)
		}
	}
}

func oraclePoint(p *AffinePoint) curvesearch.Point {
	if p.Infinity {
		return curvesearch.Infinity()
	}
	x, y := p.X, p.Y
	x.Normalize()
	y.Normalize()

	return curvesearch.Point{
		X: fieldBig(&x), Y: fieldBig(&y), Z: big.NewInt(1),
	}
}

func checkPoint(t *testing.T, name string, got *JacobianPoint,
	want curvesearch.Point) {

	t.Helper()

	aff := got.Affine()
	if aff.Infinity != want.IsInfinity() {
		t.Fatalf("%s: infinity = %v", name, aff.Infinity)
	}
	if aff.Infinity {
		return
	}
	if !aff.IsOnCurve() {
		t.Fatalf("%s: result is off the curve", name)
	}

	wx, wy := oracle.Affine(want)
	if fieldBig(&aff.X).Cmp(wx) != 0 || fieldBig(&aff.Y).Cmp(wy) != 0 {
		t.Fatalf("%s: got (%x, %x), want (%x, %x)", name,
			fieldBig(&aff.X), fieldBig(&aff.Y), wx, wy)
	}
}

func TestConstants(t *testing.T) {
	g := Generator()
	if !g.IsOnCurve() {
		t.Fatal("G is off the curve")
	}

	// The package constants must match an independent derivation.
	og := oracle.Generator()
	ox, oy := oracle.Affine(og)
	if fieldBig(&g.X).Cmp(ox) != 0 || fieldBig(&g.Y).Cmp(oy) != 0 {
		t.Fatal("G differs from the derived generator")
	}
	if limbsToBig(scalarN[:]).Cmp(bigN) != 0 {
		t.Fatal("scalarN is wrong")
	}
	d := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 384), bigN)
	if limbsToBig(scalarD[:]).Cmp(d) != 0 {
		t.Fatal("scalarD is wrong")
	}
	if limbsToBig(scalarHalfN[:]).Cmp(new(big.Int).Rsh(bigN, 1)) != 0 {
		t.Fatal("scalarHalfN is wrong")
	}

	glv, err := oracle.DeriveGLV(bigN, og)
	if err != nil {
		t.Fatal(err)
	}
	if fieldBig(&endoBeta).Cmp(glv.Beta) != 0 ||
		scalarBig(&endoLambda).Cmp(glv.Lambda) != 0 {

		t.Fatal("beta or lambda differs from the derived value")
	}
	negAy := new(big.Int).Neg(glv.A[1])
	if scalarBig(&endoNegAy).Cmp(negAy) != 0 ||
		scalarBig(&endoBy).Cmp(glv.B[1]) != 0 {

		t.Fatal("lattice basis differs from the derived value")
	}

	round := func(num *big.Int) *big.Int {
		num = new(big.Int).Lsh(num, 577)
		num.Add(num, bigN)
		return num.Quo(num, new(big.Int).Lsh(bigN, 1))
	}
	if limbsToBig(endoG1[:]).Cmp(round(glv.B[1])) != 0 ||
		limbsToBig(endoG2[:]).Cmp(round(negAy)) != 0 {

		t.Fatal("g1 or g2 differs from the derived value")
	}
}

func TestGroupLaw(t *testing.T) {
	rng := rand.New(rand.NewSource(5))
	g := Generator()
	og := oraclePoint(&g)

	inf := JacobianPoint{Infinity: true}

	for i := 0; i < 30; i++ {
		k1 := new(big.Int).Rand(rng, bigN)
		k2 := new(big.Int).Rand(rng, bigN)
		o1, o2 := oracle.Mul(k1, og), oracle.Mul(k2, og)

		s1, s2 := Scalar{bigToLimbs(k1)}, Scalar{bigToLimbs(k2)}
		p1, p2 := ScalarBaseMult(&s1), ScalarBaseMult(&s2)
		a1, a2 := p1.Affine(), p2.Affine()
		checkPoint(t, "base mult", &p1, o1)

		var r JacobianPoint
		checkPoint(t, "add", r.Add(&p1, &p2), oracle.Add(o1, o2))
		checkPoint(t, "add affine", r.AddAffine(&p1, &a2),
			oracle.Add(o1, o2))
		checkPoint(t, "double", r.Double(&p1), oracle.Double(o1))
		checkPoint(t, "add self", r.Add(&p1, &p1), oracle.Double(o1))
		checkPoint(t, "add affine self", r.AddAffine(&p1, &a1),
			oracle.Double(o1))

		var neg AffinePoint
		neg.Negate(&a1)
		checkPoint(t, "add negation", r.AddAffine(&p1, &neg),
			curvesearch.Infinity())
		checkPoint(t, "add infinity", r.Add(&p1, &inf), o1)
		checkPoint(t, "infinity add", r.AddAffine(&inf, &a1), o1)

		// Aliased outputs.
		r = p1
		checkPoint(t, "double alias", r.Double(&r), oracle.Double(o1))
		r = p1
		checkPoint(t, "add alias", r.Add(&r, &p2), oracle.Add(o1, o2))
	}
}

// splitCheck verifies one decomposition and returns the larger bit length.
func splitCheck(t *testing.T, k *Scalar) int {
	t.Helper()

	k1, k2, neg1, neg2 := splitLambda(k)
	b1, b2 := scalarBig(&k1), scalarBig(&k2)
	if neg1 {
		b1.Neg(b1)
	}
	if neg2 {
		b2.Neg(b2)
	}

	sum := new(big.Int).Mul(b2, scalarBig(&endoLambda))
	sum.Add(sum, b1).Mod(sum, bigN)
	if sum.Cmp(scalarBig(k)) != 0 {
		t.Fatalf("split of %x does not recombine", scalarBig(k))
	}

	return max(k1.bitLen(), k2.bitLen())
}

func TestSplitLambda(t *testing.T) {
	rng := rand.New(rand.NewSource(6))
	worst := 0
	for _, k := range scalarCases(rng, 20000) {
		worst = max(worst, splitCheck(t, &k))
	}

	// The bound proven in the comment on splitLambda.
	if worst > 192 {
		t.Fatalf("split halves reach %d bits", worst)
	}
	t.Logf("largest split half: %d bits", worst)
}

func TestScalarMult(t *testing.T) {
	rng := rand.New(rand.NewSource(7))
	g := Generator()
	og := oraclePoint(&g)

	scalars := scalarCases(rng, 25)
	for i := range scalars {
		a := &scalars[i]
		b := &scalars[(i*7+3)%len(scalars)]
		ab, bb := scalarBig(a), scalarBig(b)

		// Use a varying point, including G itself.
		pk := new(big.Int).Rand(rng, bigN)
		if i%5 == 0 {
			pk.SetInt64(1)
		}
		op := oracle.Mul(pk, og)
		ps := Scalar{bigToLimbs(pk)}
		pj := ScalarBaseMult(&ps)
		p := pj.Affine()

		want := oracle.Mul(ab, op)
		r := ScalarMult(a, &p)
		checkPoint(t, "ScalarMult", &r, want)
		r = scalarMultPlain(a, &p)
		checkPoint(t, "scalarMultPlain", &r, want)

		r = ScalarBaseMult(a)
		checkPoint(t, "ScalarBaseMult", &r, oracle.Mul(ab, og))

		r = DoubleScalarMult(a, &p, b)
		checkPoint(t, "DoubleScalarMult", &r,
			oracle.Add(want, oracle.Mul(bb, og)))
		r = DoubleScalarMult(nil, &p, b)
		checkPoint(t, "DoubleScalarMult nil a", &r, oracle.Mul(bb, og))
	}
}

// TestEndomorphism checks that scaling x by beta multiplies by lambda.
func TestEndomorphism(t *testing.T) {
	g := Generator()
	lg := ScalarMult(&endoLambda, &g)
	got := lg.Affine()

	var want AffinePoint
	want.X.Mul(&g.X, &endoBeta).Normalize()
	want.Y = g.Y
	if !got.Equal(&want) {
		t.Fatal("lambda*G != (beta*Gx, Gy)")
	}
}
