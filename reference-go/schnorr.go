package secp384k1

import (
	"crypto/sha512"
	"errors"
)

// This file is BIP340 moved to the 384-bit curve. The structure is the same:
// x-only public keys, an implicit even y for both the key and the nonce
// point, a challenge that commits to the key, and nonces derived from the
// key, the message and optional auxiliary randomness. Three things change
// with the size. Coordinates and scalars take 48 bytes, so a public key is 48
// bytes and a signature 96. The hash is SHA-384, whose 48-byte output matches
// the scalar size. And the tags are this scheme's own, so its hashes can't
// collide with BIP340's.
//
// The scheme is not a standard and has no test vectors outside this repo.

const (
	// PublicKeySize is the size of an x-only public key.
	PublicKeySize = 48

	// SignatureSize is the size of a signature: the x-coordinate of the
	// nonce point followed by the scalar s.
	SignatureSize = 96
)

var (
	// ErrInvalidPrivateKey is returned for a private key that is zero or
	// not below the group order.
	ErrInvalidPrivateKey = errors.New("secp384k1: private key out of range")

	// ErrInvalidPublicKey is returned for 48 bytes that aren't the
	// x-coordinate of a curve point.
	ErrInvalidPublicKey = errors.New("secp384k1: not a valid public key")

	tagAux       = tagPrefix("secp384k1/aux")
	tagNonce     = tagPrefix("secp384k1/nonce")
	tagChallenge = tagPrefix("secp384k1/challenge")
)

// tagPrefix returns SHA384(tag) || SHA384(tag), the prefix of a tagged hash.
func tagPrefix(tag string) [96]byte {
	h := sha512.Sum384([]byte(tag))

	var p [96]byte
	copy(p[:48], h[:])
	copy(p[48:], h[:])

	return p
}

// taggedHash returns SHA384(prefix || parts...).
func taggedHash(prefix *[96]byte, parts ...[]byte) [48]byte {
	h := sha512.New384()
	h.Write(prefix[:])
	for _, p := range parts {
		h.Write(p)
	}

	var out [48]byte
	h.Sum(out[:0])

	return out
}

// PrivateKey is a signing key. It stores the scalar already adjusted so that
// its public point has an even y-coordinate.
type PrivateKey struct {
	d   Scalar
	pub PublicKey
}

// PublicKey is an x-only public key, kept together with its lifted point so
// that verifying under the same key twice costs one square root, not two.
type PublicKey struct {
	point AffinePoint
	x     [48]byte
}

// NewPrivateKey builds a signing key from 48 big-endian bytes, which must
// encode an integer in [1, n-1].
func NewPrivateKey(b *[48]byte) (*PrivateKey, error) {
	var d Scalar
	if _, ok := d.SetBytes(b); !ok || d.IsZero() {
		return nil, ErrInvalidPrivateKey
	}

	p, _ := scalarBaseMultCT(&d)

	// Negate the key when its point has an odd y, so the stored scalar
	// always belongs to the even-y point that the x-only key names.
	odd := -(p.Y.n[0] & 1)
	d.condNegate(odd)
	var negY FieldVal
	negY.Negate(&p.Y).Normalize()
	p.Y.fieldSelect(&negY, odd)

	k := &PrivateKey{d: d}
	k.pub.point = p
	k.pub.x = p.X.Bytes()

	return k, nil
}

// PublicKey returns the public key of k.
func (k *PrivateKey) PublicKey() *PublicKey {
	return &k.pub
}

// ParsePublicKey lifts a 48-byte x-coordinate to the curve point with even y.
func ParsePublicKey(b *[48]byte) (*PublicKey, error) {
	var x FieldVal
	if _, ok := x.SetBytes(b); !ok {
		return nil, ErrInvalidPublicKey
	}

	pk := &PublicKey{x: *b}
	if !pk.point.LiftX(&x, false) {
		return nil, ErrInvalidPublicKey
	}

	return pk, nil
}

// Bytes returns the 48-byte x-only encoding of the key.
func (p *PublicKey) Bytes() [48]byte {
	return p.x
}

// challenge returns the scalar e = H(R.x || P.x || msg) mod n.
func challenge(rx, px *[48]byte, msg []byte) Scalar {
	h := taggedHash(&tagChallenge, rx[:], px[:], msg)

	var e Scalar
	e.SetBytes(&h)

	return e
}

// Sign signs msg. aux is optional extra randomness that is mixed into the
// nonce. Passing nil gives a deterministic signature. The signing path
// doesn't branch on the key or the nonce (see ct.go for what that claim does
// and doesn't cover).
//
// Sign doesn't verify its own output. A caller that wants protection against
// a faulted computation can call Verify on the result.
func (k *PrivateKey) Sign(msg []byte, aux *[48]byte) [SignatureSize]byte {
	var zeroAux [48]byte
	if aux == nil {
		aux = &zeroAux
	}

	// t = d xor H_aux(aux), so that neither a bad aux nor a repeated one
	// can cancel the key out of the nonce derivation.
	dBytes := k.d.Bytes()
	t := taggedHash(&tagAux, aux[:])
	for i := range t {
		t[i] ^= dBytes[i]
	}

	px := k.pub.x
	rand := taggedHash(&tagNonce, t[:], px[:], msg)

	var nonce Scalar
	nonce.SetBytes(&rand)

	r, ok := scalarBaseMultCT(&nonce)
	if !ok {
		// The hash reduced to zero modulo n, which has probability
		// about 2^-383. BIP340 fails here too.
		panic("secp384k1: zero nonce")
	}
	nonce.condNegate(-(r.Y.n[0] & 1))

	rx := r.X.Bytes()
	e := challenge(&rx, &px, msg)

	var s Scalar
	s.Mul(&e, &k.d).Add(&s, &nonce)
	sBytes := s.Bytes()

	var sig [SignatureSize]byte
	copy(sig[:48], rx[:])
	copy(sig[48:], sBytes[:])

	return sig
}

// Verify reports whether sig is a valid signature on msg under the key.
func (p *PublicKey) Verify(msg []byte, sig *[SignatureSize]byte) bool {
	var (
		rBytes = (*[48]byte)(sig[:48])
		sBytes = (*[48]byte)(sig[48:])
		r      FieldVal
		s      Scalar
	)
	if _, ok := r.SetBytes(rBytes); !ok {
		return false
	}
	if _, ok := s.SetBytes(sBytes); !ok {
		return false
	}

	// R = s*G - e*P must have x = r and an even y.
	e := challenge(rBytes, &p.x, msg)
	e.Negate(&e)
	R := DoubleScalarMult(&e, &p.point, &s)
	// A finite point has a nonzero Z. The zero check also rejects a
	// zero-value PublicKey, one that didn't come from ParsePublicKey or a
	// PrivateKey: its point (0, 0) is not on the curve and would otherwise
	// drive every coordinate of R to zero, which passes the checks below.
	if R.Infinity || R.Z.IsZero() {
		return false
	}

	// Compare x in Jacobian form first: X = r*Z^2. Most forgeries fail
	// here, before the inversion that the parity check needs.
	var z2, rz2 FieldVal
	z2.Square(&R.Z)
	rz2.Mul(&r, &z2)
	if !rz2.Equal(&R.X) {
		return false
	}

	var zi, zi3, y FieldVal
	zi.InverseVar(&R.Z)
	zi3.Square(&zi).Mul(&zi3, &zi)
	y.Mul(&R.Y, &zi3)

	return !y.IsOdd()
}
