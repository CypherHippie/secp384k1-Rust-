package secp384k1

import (
	"math/big"
	"math/rand"
	"testing"
)

func randKey(rng *rand.Rand) *PrivateKey {
	for {
		var b [48]byte
		rng.Read(b[:])
		if k, err := NewPrivateKey(&b); err == nil {
			return k
		}
	}
}

// TestScalarBaseMultCT checks the constant-time fixed-base multiplication
// against the variable-time one, including digits of zero and the scalars
// that make the accumulator meet a table entry.
func TestScalarBaseMultCT(t *testing.T) {
	rng := rand.New(rand.NewSource(21))
	cases := scalarCases(rng, 300)

	// Scalars with a single nonzero digit, and with two equal digits in
	// adjacent positions.
	for i := 0; i < 96; i++ {
		for _, d := range []uint64{1, 15} {
			var k Scalar
			k.n[i/16] = d << (uint(i%16) * 4)
			k.reduceOnce(0)
			cases = append(cases, k)
		}
	}

	for _, k := range cases {
		got, ok := scalarBaseMultCT(&k)
		want := ScalarBaseMult(&k)
		if ok == want.Infinity {
			t.Fatalf("identity flag wrong for %x", scalarBig(&k))
		}
		if !ok {
			continue
		}
		wantAff := want.Affine()
		if !got.Equal(&wantAff) || !got.IsOnCurve() {
			t.Fatalf("scalarBaseMultCT mismatch for %x", scalarBig(&k))
		}
	}
}

// TestAddMixedComplete checks the complete formula on the inputs the usual
// formulas treat as special: the identity, doubling, and inverse points.
func TestAddMixedComplete(t *testing.T) {
	g := Generator()
	var negG AffinePoint
	negG.Negate(&g)

	toAffine := func(p *projPoint) (AffinePoint, bool) {
		if p.z.IsZero() {
			return AffinePoint{}, false
		}
		var zi FieldVal
		zi.Inverse(&p.z)
		var r AffinePoint
		r.X.Mul(&p.x, &zi).Normalize()
		r.Y.Mul(&p.y, &zi).Normalize()
		return r, true
	}

	// Identity plus G.
	var p projPoint
	p.y.SetInt(1)
	p.addMixedComplete(&g)
	if a, ok := toAffine(&p); !ok || !a.Equal(&g) {
		t.Fatal("0 + G != G")
	}

	// G plus G.
	p.addMixedComplete(&g)
	var two Scalar
	two.SetInt(2)
	want := ScalarBaseMult(&two)
	wantAff := want.Affine()
	if a, ok := toAffine(&p); !ok || !a.Equal(&wantAff) {
		t.Fatal("G + G != 2G")
	}

	// 2G minus G minus G.
	p.addMixedComplete(&negG)
	if a, ok := toAffine(&p); !ok || !a.Equal(&g) {
		t.Fatal("2G - G != G")
	}
	p.addMixedComplete(&negG)
	if _, ok := toAffine(&p); ok {
		t.Fatal("G - G is not the identity")
	}
}

func TestSchnorr(t *testing.T) {
	rng := rand.New(rand.NewSource(31))

	for i := 0; i < 200; i++ {
		key := randKey(rng)
		pub := key.PublicKey()

		// The stored point has an even y, lies on the curve, and
		// parses back from its bytes.
		if pub.point.Y.IsOdd() || !pub.point.IsOnCurve() {
			t.Fatal("public point is not the even-y point")
		}
		xb := pub.Bytes()
		parsed, err := ParsePublicKey(&xb)
		if err != nil || !parsed.point.Equal(&pub.point) {
			t.Fatal("public key does not round-trip")
		}

		// The key matches the oracle's d*G up to sign.
		dGx, _ := oracle.Affine(
			oracle.Mul(scalarBig(&key.d), oracle.Generator()),
		)
		if dGx.Cmp(fieldBig(&pub.point.X)) != 0 {
			t.Fatal("public key is not d*G")
		}

		msg := make([]byte, rng.Intn(100))
		rng.Read(msg)
		var aux [48]byte
		rng.Read(aux[:])

		auxPtr := &aux
		if i%2 == 0 {
			auxPtr = nil
		}
		sig := key.Sign(msg, auxPtr)
		if !parsed.Verify(msg, &sig) {
			t.Fatal("valid signature rejected")
		}
		if i%2 == 0 && sig != key.Sign(msg, nil) {
			t.Fatal("signing without aux is not deterministic")
		}

		// Any single bit flip in the signature, the message or the
		// key must be rejected.
		bad := sig
		bad[rng.Intn(len(bad))] ^= 1 << uint(rng.Intn(8))
		if parsed.Verify(msg, &bad) {
			t.Fatal("corrupted signature accepted")
		}
		if parsed.Verify(append(msg, 0), &sig) {
			t.Fatal("signature accepted for another message")
		}
		other := randKey(rng).PublicKey()
		if other.Verify(msg, &sig) {
			t.Fatal("signature accepted under another key")
		}

		// A signature with the nonce point negated has the right x
		// and an odd y, and must be rejected: s' = -s + 2*e*d gives
		// R' = -R.
		rx := (*[48]byte)(sig[:48])
		e := challenge(rx, &xb, msg)
		var s, twoED Scalar
		s.SetBytes((*[48]byte)(sig[48:]))
		twoED.Mul(&e, &key.d).Add(&twoED, &twoED)
		s.Negate(&s).Add(&s, &twoED)
		neg := sig
		sb := s.Bytes()
		copy(neg[48:], sb[:])
		if parsed.Verify(msg, &neg) {
			t.Fatal("signature with odd-y nonce point accepted")
		}
	}
}

// TestSchnorrEncoding checks the range checks on keys and signatures.
func TestSchnorrEncoding(t *testing.T) {
	var zero [48]byte
	if _, err := NewPrivateKey(&zero); err == nil {
		t.Fatal("zero private key accepted")
	}
	var nb [48]byte
	bigN.FillBytes(nb[:])
	if _, err := NewPrivateKey(&nb); err == nil {
		t.Fatal("private key n accepted")
	}

	var pb [48]byte
	bigP.FillBytes(pb[:])
	if _, err := ParsePublicKey(&pb); err == nil {
		t.Fatal("public key p accepted")
	}

	// x = 5 is not on the curve when 5^3 + 7 is a non-residue. Find
	// such an x instead of assuming one.
	for x := int64(0); ; x++ {
		rhs := new(big.Int).Exp(big.NewInt(x), big.NewInt(3), bigP)
		rhs.Add(rhs, big.NewInt(curveB))
		if big.Jacobi(rhs, bigP) == -1 {
			var xb [48]byte
			big.NewInt(x).FillBytes(xb[:])
			if _, err := ParsePublicKey(&xb); err == nil {
				t.Fatalf("x = %d accepted as a public key", x)
			}
			break
		}
	}

	rng := rand.New(rand.NewSource(41))
	key := randKey(rng)
	msg := []byte("range checks")
	sig := key.Sign(msg, nil)

	// r = p and s = n are out of range. A non-canonical encoding that is
	// congruent to a valid one, r + p or s + n, only fits in 48 bytes for
	// r below 2^28 or s below 2^193, which no signature made here has, so
	// the boundary values are what there is to test.
	high := sig
	copy(high[:48], pb[:])
	if key.PublicKey().Verify(msg, &high) {
		t.Fatal("r = p accepted")
	}
	high = sig
	copy(high[48:], nb[:])
	if key.PublicKey().Verify(msg, &high) {
		t.Fatal("s = n accepted")
	}
}

// TestSchnorrZeroKey checks that a PublicKey that was never initialized
// rejects everything. Its point is (0, 0), which is not on the curve.
func TestSchnorrZeroKey(t *testing.T) {
	rng := rand.New(rand.NewSource(61))

	var pk PublicKey
	for i := 0; i < 200; i++ {
		var sig [SignatureSize]byte
		rng.Read(sig[:])
		sig[0] &= 0x7f
		sig[48] &= 0x7f
		if pk.Verify([]byte("anything"), &sig) {
			t.Fatal("zero-value public key accepted a signature")
		}
	}
}

func BenchmarkSchnorrSign(b *testing.B) {
	key := randKey(rand.New(rand.NewSource(1)))
	msg := make([]byte, 32)
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		msg[0] = byte(i)
		key.Sign(msg, nil)
	}
}

func BenchmarkSchnorrVerify(b *testing.B) {
	key := randKey(rand.New(rand.NewSource(1)))
	msg := make([]byte, 32)
	sig := key.Sign(msg, nil)
	pub := key.PublicKey()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if !pub.Verify(msg, &sig) {
			b.Fatal("verify failed")
		}
	}
}

func BenchmarkParsePublicKey(b *testing.B) {
	key := randKey(rand.New(rand.NewSource(1)))
	xb := key.PublicKey().Bytes()
	for i := 0; i < b.N; i++ {
		if _, err := ParsePublicKey(&xb); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkScalarBaseMultCT(b *testing.B) {
	_, _, k, _, _ := benchInputs()
	for i := 0; i < b.N; i++ {
		scalarBaseMultCT(&k)
	}
}

func BenchmarkBaseLookup(b *testing.B) {
	genOnce.Do(initTables)
	var e AffinePoint
	for i := 0; i < b.N; i++ {
		baseLookup(&e, &baseTable[i%96], uint64(i%16))
	}
}
