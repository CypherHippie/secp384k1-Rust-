//! BIP340 moved to the 384-bit curve.
//!
//! The structure is the same: x-only public keys, an implicit even y for both
//! the key and the nonce point, a challenge that commits to the key, and
//! nonces derived from the key, the message and optional auxiliary
//! randomness. Three things change with the size. Coordinates and scalars
//! take 48 bytes, so a public key is 48 bytes and a signature 96. The hash is
//! SHA-384, whose 48-byte output matches the scalar size. And the tags are
//! this scheme's own, so its hashes cannot collide with BIP340's.
//!
//! The scheme is not a standard and has no test vectors outside this repo.

use crate::arith::mask_from_bit;
use crate::ct::{scalar_base_mult_blinded, scalar_base_mult_ct, Blinding};
use crate::ecmult::double_scalar_mult;
use crate::error::Error;
use crate::field::FieldVal;
use crate::group::generator;
use crate::group::AffinePoint;
use crate::msm::multi_scalar_mult;
use crate::scalar::Scalar;
use crate::sha384::Sha384;
use crate::zeroize::Zeroize;

/// The size of an x-only public key.
pub const PUBLIC_KEY_SIZE: usize = 48;

/// The size of a signature: the x-coordinate of the nonce point followed by
/// the scalar `s`.
pub const SIGNATURE_SIZE: usize = 96;

/// A signature.
pub type Signature = [u8; SIGNATURE_SIZE];

const TAG_AUX: &str = "secp384k1/aux";
const TAG_NONCE: &str = "secp384k1/nonce";
const TAG_CHALLENGE: &str = "secp384k1/challenge";
const TAG_BATCH_SEED: &str = "secp384k1/batch-seed";
const TAG_BATCH_COEF: &str = "secp384k1/batch-coef";

/// One entry of a batch: the key, the message and the signature on it.
pub type BatchItem<'a> = (&'a PublicKey, &'a [u8], &'a Signature);

/// Returns `SHA384(prefix || parts...)` where the prefix is `SHA384(tag) ||
/// SHA384(tag)`.
fn tagged_hash(tag: &str, parts: &[&[u8]]) -> [u8; 48] {
    let th = Sha384::digest(tag.as_bytes());
    let mut h = Sha384::new();
    h.update(&th);
    h.update(&th);
    for p in parts {
        h.update(p);
    }
    h.finalize()
}

/// A signing key. It stores the scalar already adjusted so that its public
/// point has an even y-coordinate.
///
/// The scalar is wiped when the key is dropped. The key is deliberately not
/// `Clone` or `Copy`, and its `Debug` output is a placeholder.
pub struct PrivateKey {
    pub(crate) d: Scalar,
    public: PublicKey,
}

/// An x-only public key, kept together with its lifted point so that
/// verifying under the same key twice costs one square root, not two.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicKey {
    pub(crate) point: AffinePoint,
    x: [u8; 48],
}

impl Drop for PrivateKey {
    fn drop(&mut self) {
        self.d.zeroize();
    }
}

impl core::fmt::Debug for PrivateKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("PrivateKey")
            .field("public", &self.public)
            .finish_non_exhaustive()
    }
}

impl PrivateKey {
    /// Builds a signing key from 48 big-endian bytes, which must encode an
    /// integer in `[1, n-1]`.
    pub fn from_bytes(b: &[u8; 48]) -> Result<PrivateKey, Error> {
        let (mut d, ok) = Scalar::from_bytes_reduced(b);
        if !ok || d.is_zero() {
            d.zeroize();
            return Err(Error::InvalidPrivateKey);
        }

        Ok(PrivateKey::from_scalar(d))
    }

    /// Builds the key for a scalar already known to be in `[1, n-1]`. It
    /// does not branch on the scalar.
    pub(crate) fn from_scalar(mut d: Scalar) -> PrivateKey {
        let (mut p, _) = scalar_base_mult_ct(&d);

        // Negate the key when its point has an odd y, so the stored scalar
        // always belongs to the even-y point that the x-only key names.
        let odd = mask_from_bit(p.y.n[0] & 1);
        d.cond_negate(odd);
        let neg_y = p.y.negate().normalize();
        p.y.select_assign(&neg_y, odd);

        let x = p.x.to_bytes();
        PrivateKey {
            d,
            public: PublicKey { point: p, x },
        }
    }

    /// Builds a key from a raw scalar without range checks, for the
    /// side-channel test tools.
    #[cfg(feature = "testing-hooks")]
    #[doc(hidden)]
    pub fn from_scalar_for_testing(d: Scalar) -> PrivateKey {
        PrivateKey::from_scalar(d)
    }

    /// Returns the public key.
    pub fn public_key(&self) -> &PublicKey {
        &self.public
    }

    /// Signs `msg`. `aux` is optional extra randomness that is mixed into the
    /// nonce. Passing `None` gives a deterministic signature. The signing
    /// path does not branch on the key or the nonce (see [`crate::ct`] for
    /// what that claim does and does not cover).
    ///
    /// `sign` does not verify its own output. A caller that wants protection
    /// against a faulted computation can use [`sign_verified`].
    ///
    /// It fails only when the nonce hash reduces to zero, which has
    /// probability about `2^-383`. BIP340 fails there too.
    ///
    /// [`sign_verified`]: PrivateKey::sign_verified
    pub fn sign(&self, msg: &[u8], aux: Option<&[u8; 48]>) -> Result<Signature, Error> {
        self.sign_with(msg, aux, scalar_base_mult_ct)
    }

    /// Signs like [`sign`](PrivateKey::sign) with two countermeasures against
    /// power and fault analysis: the nonce multiplication runs under the
    /// scalar blinding `blind`, and its projective accumulator is scaled by a
    /// random field element derived from `rand` and the nonce. The output is
    /// identical to `sign` for the same `msg` and `aux`.
    ///
    /// `rand` should be 48 fresh random bytes per call. If it is predictable
    /// the signature is still correct and the projective randomization is
    /// still unpredictable to anyone who does not know the nonce. The
    /// blinding context should be seeded from the system's random number
    /// generator and refreshed with [`Blinding::reblind`] now and then. The
    /// scalar arithmetic that forms `s` is not blinded.
    pub fn sign_blinded(
        &self,
        msg: &[u8],
        aux: Option<&[u8; 48]>,
        blind: &Blinding,
        rand: &[u8; 48],
    ) -> Result<Signature, Error> {
        self.sign_with(msg, aux, |k| {
            let mut h = Sha384::new();
            h.update(b"secp384k1/zrand");
            h.update(rand);
            h.update(&k.to_bytes());
            let mut d = h.finalize();
            let z = FieldVal::from_bytes_reduced(&d).0;
            d.zeroize();
            scalar_base_mult_blinded(k, blind, &z)
        })
    }

    /// Like [`sign_blinded`](PrivateKey::sign_blinded), and verifies the
    /// signature before returning it.
    pub fn sign_blinded_verified(
        &self,
        msg: &[u8],
        aux: Option<&[u8; 48]>,
        blind: &Blinding,
        rand: &[u8; 48],
    ) -> Result<Signature, Error> {
        let sig = self.sign_blinded(msg, aux, blind, rand)?;
        if self.public.verify(msg, &sig) {
            Ok(sig)
        } else {
            Err(Error::FaultDetected)
        }
    }

    fn sign_with<F>(
        &self,
        msg: &[u8],
        aux: Option<&[u8; 48]>,
        base_mult: F,
    ) -> Result<Signature, Error>
    where
        F: FnOnce(&Scalar) -> (AffinePoint, bool),
    {
        let zero_aux = [0u8; 48];
        let aux = aux.unwrap_or(&zero_aux);

        // t = d xor H_aux(aux), so that neither a bad aux nor a repeated one
        // can cancel the key out of the nonce derivation.
        let mut d_bytes = self.d.to_bytes();
        let mut t = tagged_hash(TAG_AUX, &[aux]);
        for (ti, di) in t.iter_mut().zip(d_bytes.iter()) {
            *ti ^= di;
        }

        let px = self.public.x;
        let mut rand = tagged_hash(TAG_NONCE, &[&t, &px, msg]);
        let (mut nonce, _) = Scalar::from_bytes_reduced(&rand);
        d_bytes.zeroize();
        t.zeroize();
        rand.zeroize();

        let (r, ok) = base_mult(&nonce);
        if !ok {
            nonce.zeroize();
            return Err(Error::ZeroNonce);
        }
        nonce.cond_negate(mask_from_bit(r.y.n[0] & 1));

        let rx = r.x.to_bytes();
        let e = challenge(&rx, &px, msg);

        let mut s = e * self.d + nonce;
        let s_bytes = s.to_bytes();
        nonce.zeroize();
        s.zeroize();

        let mut sig = [0u8; SIGNATURE_SIZE];
        sig[..48].copy_from_slice(&rx);
        sig[48..].copy_from_slice(&s_bytes);
        Ok(sig)
    }

    /// Signs `msg` and checks the signature before returning it, so that a
    /// computation corrupted by a fault is caught instead of released. It
    /// costs one verification more than [`sign`](PrivateKey::sign) and
    /// returns the same bytes.
    pub fn sign_verified(&self, msg: &[u8], aux: Option<&[u8; 48]>) -> Result<Signature, Error> {
        let sig = self.sign(msg, aux)?;
        if self.public.verify(msg, &sig) {
            Ok(sig)
        } else {
            Err(Error::FaultDetected)
        }
    }
}

impl PublicKey {
    /// Lifts a 48-byte x-coordinate to the curve point with even y.
    pub fn from_bytes(b: &[u8; 48]) -> Result<PublicKey, Error> {
        let x = FieldVal::from_bytes(b).ok_or(Error::InvalidPublicKey)?;
        let point = AffinePoint::lift_x(&x, false).ok_or(Error::InvalidPublicKey)?;
        Ok(PublicKey { point, x: *b })
    }

    /// Returns the 48-byte x-only encoding of the key.
    pub fn to_bytes(&self) -> [u8; 48] {
        self.x
    }

    /// Reports whether `sig` is a valid signature on `msg` under the key.
    #[must_use]
    pub fn verify(&self, msg: &[u8], sig: &Signature) -> bool {
        let r_bytes: &[u8; 48] = sig[..48].try_into().unwrap();
        let s_bytes: &[u8; 48] = sig[48..].try_into().unwrap();

        let Some(r) = FieldVal::from_bytes(r_bytes) else {
            return false;
        };
        let Some(s) = Scalar::from_bytes(s_bytes) else {
            return false;
        };

        // R = s*G - e*P must have x = r and an even y.
        let e = challenge(r_bytes, &self.x, msg).negate();
        let big_r = double_scalar_mult(Some(&e), &self.point, Some(&s));

        // A finite point has a nonzero Z.
        if big_r.infinity || big_r.z.is_zero() {
            return false;
        }

        // Compare x in Jacobian form first: X = r*Z^2. Most forgeries fail
        // here, before the inversion that the parity check needs.
        let z2 = big_r.z.square();
        if r * z2 != big_r.x {
            return false;
        }

        let zi = big_r.z.inverse_var();
        let zi3 = zi.square() * zi;
        let y = big_r.y * zi3;
        !y.is_odd()
    }
}

/// Returns the scalar `e = H(R.x || P.x || msg) mod n`.
pub(crate) fn challenge(rx: &[u8; 48], px: &[u8; 48], msg: &[u8]) -> Scalar {
    let h = tagged_hash(TAG_CHALLENGE, &[rx, px, msg]);
    Scalar::from_bytes_reduced(&h).0
}

/// Verifies many signatures at once. It returns true when every signature is
/// valid, and false when any is invalid (or malformed). An empty batch is
/// valid.
///
/// Each signature `(R, s)` on `m` under `P` satisfies `s*G - R - e*P = 0`.
/// The batch checks a random linear combination of these equations,
///
/// ```text
/// (sum a_i*s_i)*G - sum a_i*R_i - sum (a_i*e_i)*P_i = 0,
/// ```
///
/// with one multi-scalar multiplication ([`multi_scalar_mult`]) instead of
/// one double multiplication per signature. The coefficient `a_0` is 1 and
/// the others are 128-bit values derived by hashing the whole batch, so a
/// batch containing an invalid signature passes with probability about
/// `2^-128` over the hash, and nobody who has to commit to the signatures
/// first can steer it. The check matches single verification: the nonce point
/// is the point with x-coordinate `r` and even y, as in
/// [`PublicKey::verify`].
///
/// Batches below eight signatures are checked one by one, since the batch
/// equation is slower there. A false result does not say which entry failed. Use [`find_invalid`] for
/// that. Everything here is public data and runs in variable time.
#[must_use]
pub fn verify_batch(items: &[BatchItem<'_>]) -> bool {
    if items.len() < BATCH_MIN {
        return items.iter().all(|(pk, msg, sig)| pk.verify(msg, sig));
    }
    verify_batch_core(items)
}

/// Below this many signatures the batch equation costs more than checking
/// each signature (measured: 2 signatures take about twice as long batched,
/// and 8 take about 10% less).
const BATCH_MIN: usize = 8;

/// The batch equation itself, without the small-batch shortcut, so that the
/// tests can exercise it at every size.
pub(crate) fn verify_batch_core(items: &[BatchItem<'_>]) -> bool {
    if items.is_empty() {
        return true;
    }

    // Parse everything first, so malformed input is rejected before any
    // curve arithmetic.
    let mut parsed = Vec::with_capacity(items.len());
    let mut seed_hash = Sha384::new();
    let th = Sha384::digest(TAG_BATCH_SEED.as_bytes());
    seed_hash.update(&th);
    seed_hash.update(&th);
    seed_hash.update(&(items.len() as u64).to_be_bytes());
    for (pk, msg, sig) in items {
        let r_bytes: &[u8; 48] = sig[..48].try_into().unwrap();
        let s_bytes: &[u8; 48] = sig[48..].try_into().unwrap();
        let Some(r) = FieldVal::from_bytes(r_bytes) else {
            return false;
        };
        let Some(s) = Scalar::from_bytes(s_bytes) else {
            return false;
        };
        let Some(big_r) = AffinePoint::lift_x(&r, false) else {
            return false;
        };
        let e = challenge(r_bytes, &pk.x, msg);
        parsed.push((big_r, s, e, &pk.point));

        seed_hash.update(&pk.x);
        seed_hash.update(&sig[..]);
        seed_hash.update(&(msg.len() as u64).to_be_bytes());
        seed_hash.update(msg);
    }
    let seed = seed_hash.finalize();

    let mut s_sum = Scalar::ZERO;
    let mut scalars = Vec::with_capacity(2 * items.len());
    let mut points = Vec::with_capacity(2 * items.len());
    for (i, (big_r, s, e, pk_point)) in parsed.iter().enumerate() {
        let a = if i == 0 {
            Scalar::ONE
        } else {
            let h = tagged_hash(TAG_BATCH_COEF, &[&seed, &(i as u64).to_be_bytes()]);
            let mut a = Scalar::ZERO;
            // The first 16 bytes, as a 128-bit big-endian integer.
            a.n[1] = u64::from_be_bytes(h[0..8].try_into().unwrap());
            a.n[0] = u64::from_be_bytes(h[8..16].try_into().unwrap());
            a
        };
        s_sum = s_sum + a * *s;
        scalars.push(a.negate());
        points.push(*big_r);
        scalars.push((a * *e).negate());
        points.push(**pk_point);
    }

    let rest = multi_scalar_mult(&scalars, &points);
    let g = generator();
    let gpart = double_scalar_mult(None, &g, Some(&s_sum));
    let total = if gpart.infinity {
        rest
    } else {
        rest.add(&gpart)
    };
    total.infinity || total.z.is_zero()
}

/// Returns the indices of the invalid entries. It runs the batch check first,
/// which costs one multi-scalar multiplication when everything is valid, and
/// falls back to checking each entry only when the batch fails.
pub fn find_invalid(items: &[BatchItem<'_>]) -> Vec<usize> {
    if verify_batch(items) {
        return Vec::new();
    }
    items
        .iter()
        .enumerate()
        .filter(|(_, (pk, msg, sig))| !pk.verify(msg, sig))
        .map(|(i, _)| i)
        .collect()
}
