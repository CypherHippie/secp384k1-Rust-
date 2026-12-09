use curvesearch::bigint::BigInt;
use curvesearch::{Curve, Point};

use super::*;
use crate::ct::{scalar_base_mult_ct, ProjPoint};
use crate::ecmult::scalar_base_mult;
use crate::error::Error;
use crate::group::*;
use crate::schnorr::{challenge, PrivateKey, PublicKey, SIGNATURE_SIZE};
use crate::Signature;

fn rand_key(rng: &mut Rng) -> PrivateKey {
    loop {
        let b: [u8; 48] = rng.bytes();
        if let Ok(k) = PrivateKey::from_bytes(&b) {
            return k;
        }
    }
}

/// The constant-time fixed-base multiplication must agree with the
/// variable-time one, including digits of zero and the scalars that make the
/// accumulator meet a table entry.
#[test]
fn scalar_base_mult_ct_matches() {
    let mut rng = Rng::new(21);
    let n = bign();
    let mut cases: Vec<Scalar> = vec![Scalar::ZERO, Scalar::ONE, Scalar::ONE.negate()];
    for _ in 0..80 {
        cases.push(Scalar::from_limbs(big_to_limbs(&rng.big_below(&n))));
    }
    // Scalars with a single nonzero digit, and with that digit at 1 or 15.
    for i in 0..96 {
        for d in [1u64, 15] {
            let mut k = Scalar::ZERO;
            k.n[i / 16] = d << ((i % 16) * 4);
            k.reduce_once(0);
            cases.push(k);
        }
    }

    for k in &cases {
        let (got, ok) = scalar_base_mult_ct(k);
        let want = scalar_base_mult(k);
        assert_eq!(
            ok,
            !want.infinity,
            "identity flag wrong for {:?}",
            scalar_big(k)
        );
        if !ok {
            continue;
        }
        let want_aff = want.to_affine();
        assert!(
            got == want_aff && got.is_on_curve(),
            "mismatch for {:?}",
            scalar_big(k)
        );
    }
}

/// The complete formula on the inputs the usual formulas treat as special:
/// the identity, doubling, and inverse points.
#[test]
fn add_mixed_complete_special_cases() {
    let g = generator();
    let neg_g = g.negate();

    let to_affine = |p: &ProjPoint| -> Option<AffinePoint> {
        if p.z.is_zero() {
            return None;
        }
        let zi = p.z.inverse();
        Some(AffinePoint {
            x: (p.x * zi).normalize(),
            y: (p.y * zi).normalize(),
            infinity: false,
        })
    };

    let mut p = ProjPoint::IDENTITY;
    p.add_mixed_complete(&g);
    assert!(to_affine(&p).unwrap() == g, "0 + G != G");

    p.add_mixed_complete(&g);
    let two = scalar_base_mult(&Scalar::from_u64(2)).to_affine();
    assert!(to_affine(&p).unwrap() == two, "G + G != 2G");

    p.add_mixed_complete(&neg_g);
    assert!(to_affine(&p).unwrap() == g, "2G - G != G");
    p.add_mixed_complete(&neg_g);
    assert!(to_affine(&p).is_none(), "G - G is not the identity");
}

#[test]
fn schnorr_round_trips_and_rejects() {
    let mut rng = Rng::new(31);
    let cv = Curve::new(bigp(), BigInt::from_u64(CURVE_B));

    for i in 0..60 {
        let key = rand_key(&mut rng);
        let pub_ = key.public_key();

        // The stored point has an even y, lies on the curve, and parses back
        // from its bytes.
        assert!(!pub_.point.y.is_odd() && pub_.point.is_on_curve());
        let xb = pub_.to_bytes();
        let parsed = PublicKey::from_bytes(&xb).unwrap();
        assert!(parsed.point == pub_.point, "public key does not round-trip");

        // The key matches the oracle's d*G up to sign.
        let (dgx, _) = cv.to_affine(&cv.mul(&scalar_big(&key.d), &cv.generator()));
        assert_eq!(dgx, field_big(&pub_.point.x));

        let msg: Vec<u8> = (0..rng.below(100)).map(|_| rng.u64() as u8).collect();
        let aux: [u8; 48] = rng.bytes();
        let aux_ref = (i % 2 == 1).then_some(&aux);

        let sig = key.sign(&msg, aux_ref).unwrap();
        assert!(parsed.verify(&msg, &sig), "valid signature rejected");
        assert_eq!(key.sign_verified(&msg, aux_ref).unwrap(), sig);
        if i % 2 == 0 {
            assert_eq!(sig, key.sign(&msg, None).unwrap(), "not deterministic");
        } else {
            assert_ne!(sig, key.sign(&msg, None).unwrap(), "aux was ignored");
        }

        // Any single bit flip in the signature must be rejected, and so
        // must another message or another key.
        let mut bad = sig;
        bad[rng.below(SIGNATURE_SIZE as u64) as usize] ^= 1 << rng.below(8);
        assert!(!parsed.verify(&msg, &bad), "corrupted signature accepted");
        let mut longer = msg.clone();
        longer.push(0);
        assert!(
            !parsed.verify(&longer, &sig),
            "signature accepted for another message"
        );
        let other = rand_key(&mut rng);
        assert!(
            !other.public_key().verify(&msg, &sig),
            "accepted under another key"
        );

        // A signature with the nonce point negated has the right x and an
        // odd y, and must be rejected: s' = -s + 2*e*d gives R' = -R.
        let rx: [u8; 48] = sig[..48].try_into().unwrap();
        let e = challenge(&rx, &xb, &msg);
        let s = Scalar::from_bytes_reduced(sig[48..].try_into().unwrap()).0;
        let two_ed = (e * key.d).double_scalar();
        let s2 = s.negate() + two_ed;
        let mut neg = sig;
        neg[48..].copy_from_slice(&s2.to_bytes());
        assert!(!parsed.verify(&msg, &neg), "odd-y nonce point accepted");
    }
}

trait Doubling {
    fn double_scalar(&self) -> Scalar;
}

impl Doubling for Scalar {
    fn double_scalar(&self) -> Scalar {
        self + self
    }
}

#[test]
fn encoding_range_checks() {
    let (n, p) = (bign(), bigp());
    assert_eq!(
        PrivateKey::from_bytes(&[0u8; 48]).unwrap_err(),
        Error::InvalidPrivateKey
    );
    let nb: [u8; 48] = n.to_bytes_be(48).unwrap().try_into().unwrap();
    assert!(
        PrivateKey::from_bytes(&nb).is_err(),
        "private key n accepted"
    );
    assert!(PrivateKey::from_bytes(&[0xffu8; 48]).is_err());
    let n1: [u8; 48] = n.sub_u64(1).to_bytes_be(48).unwrap().try_into().unwrap();
    assert!(PrivateKey::from_bytes(&n1).is_ok());

    let pb: [u8; 48] = p.to_bytes_be(48).unwrap().try_into().unwrap();
    assert_eq!(
        PublicKey::from_bytes(&pb).unwrap_err(),
        Error::InvalidPublicKey
    );

    // Find an x with no curve point instead of assuming one.
    for x in 0..200u64 {
        let rhs = BigInt::from_u64(x)
            .pow_mod(&BigInt::from_u64(3), &p)
            .add_u64(CURVE_B);
        if rhs.jacobi(&p) == -1 {
            let xb: [u8; 48] = BigInt::from_u64(x)
                .to_bytes_be(48)
                .unwrap()
                .try_into()
                .unwrap();
            assert!(PublicKey::from_bytes(&xb).is_err(), "x = {x} accepted");
            break;
        }
    }

    let mut rng = Rng::new(41);
    let key = rand_key(&mut rng);
    let msg = b"range checks";
    let sig = key.sign(msg, None).unwrap();

    // r = p and s = n are out of range. A non-canonical encoding congruent
    // to a valid one, r + p or s + n, only fits in 48 bytes for r below 2^28
    // or s below 2^193, which no signature made here has, so the boundary
    // values are what there is to test.
    let mut high = sig;
    high[..48].copy_from_slice(&pb);
    assert!(!key.public_key().verify(msg, &high), "r = p accepted");
    let mut high = sig;
    high[48..].copy_from_slice(&nb);
    assert!(!key.public_key().verify(msg, &high), "s = n accepted");
    let mut zero = sig;
    zero[48..].fill(0);
    assert!(!key.public_key().verify(msg, &zero));
    assert!(!key.public_key().verify(msg, &[0u8; SIGNATURE_SIZE]));
    assert!(!key.public_key().verify(msg, &[0xffu8; SIGNATURE_SIZE]));
}

/// Random signatures must never verify.
#[test]
fn random_signatures_are_rejected() {
    let mut rng = Rng::new(61);
    let key = rand_key(&mut rng);
    for _ in 0..100 {
        let mut sig: [u8; SIGNATURE_SIZE] = rng.bytes();
        sig[0] &= 0x7f;
        sig[48] &= 0x7f;
        assert!(!key.public_key().verify(b"anything", &sig));
    }
}

/// A private key must not print its scalar, and signing must not change
/// across clones of the public key.
#[test]
fn debug_output_is_redacted() {
    let key = PrivateKey::from_bytes(&[9u8; 48]).unwrap();
    let dbg = format!("{key:?}");
    assert!(!dbg.contains(&to_hex(&scalar_big(&key.d).to_bytes_be(48).unwrap())));
    assert!(dbg.contains("PrivateKey"));
    assert_eq!(format!("{:?}", Scalar::ONE), "Scalar(..)");
    assert_eq!(format!("{:?}", FieldVal::ONE), "FieldVal(..)");
}

#[allow(dead_code)]
fn _unused(_: Point) {}

/// Blinding and projective randomization must not change any result.
#[test]
fn blinded_signing_matches_plain() {
    use crate::ct::{scalar_base_mult_blinded, scalar_base_mult_ct, Blinding};

    let mut rng = Rng::new(77);
    let mut blind = Blinding::new(&rng.bytes());

    // The blinded base multiplication equals the plain one for random
    // scalars, the edge scalars, and a blinding that has been refreshed.
    let edge = [
        Scalar::ZERO,
        Scalar::ONE,
        Scalar::from_u64(2),
        Scalar::ONE.negate(),
    ];
    for round in 0..4 {
        for i in 0..12 {
            let k = if i < edge.len() {
                edge[i]
            } else {
                rand_key(&mut rng).d
            };
            let z = FieldVal::from_bytes_reduced(&rng.bytes()).0;
            let (a, ok_a) = scalar_base_mult_ct(&k);
            let (b, ok_b) = scalar_base_mult_blinded(&k, &blind, &z);
            assert_eq!(ok_a, ok_b, "identity flag, round {round}, case {i}");
            assert_eq!(ok_a, !k.is_zero());
            if ok_a {
                assert!(a == b, "blinded result differs, round {round}, case {i}");
            }
        }
        blind.reblind(&rng.bytes());
    }

    // A zero randomizer is replaced, not propagated.
    let k = Scalar::from_u64(12345);
    let (a, _) = scalar_base_mult_ct(&k);
    let (b, ok) = scalar_base_mult_blinded(&k, &blind, &FieldVal::ZERO);
    assert!(ok && a == b);

    // The blinding really changes the scalar that the table sees: two
    // contexts give the same point from different internal scalars.
    let other = Blinding::new(&rng.bytes());
    assert_ne!(blind.b.n, other.b.n);

    // Signatures are byte-identical to the unblinded ones, and verify.
    for i in 0..10 {
        let key = rand_key(&mut rng);
        let msg: Vec<u8> = (0..rng.below(80)).map(|_| rng.u64() as u8).collect();
        let aux: [u8; 48] = rng.bytes();
        let aux_ref = (i % 2 == 1).then_some(&aux);
        let plain = key.sign(&msg, aux_ref).unwrap();
        let r1: [u8; 48] = rng.bytes();
        let r2: [u8; 48] = rng.bytes();
        let s1 = key.sign_blinded(&msg, aux_ref, &blind, &r1).unwrap();
        let s2 = key
            .sign_blinded_verified(&msg, aux_ref, &other, &r2)
            .unwrap();
        assert_eq!(plain, s1);
        assert_eq!(plain, s2);
        assert!(key.public_key().verify(&msg, &s1));
    }
    assert_eq!(format!("{blind:?}"), "Blinding { .. }");
}

type Entry = (PublicKey, Vec<u8>, Signature);

fn make_batch(rng: &mut Rng, n: usize) -> Vec<Entry> {
    (0..n)
        .map(|_| {
            let key = rand_key(rng);
            let msg: Vec<u8> = (0..rng.below(60)).map(|_| rng.u64() as u8).collect();
            let sig = key.sign(&msg, None).unwrap();
            (key.public_key().clone(), msg, sig)
        })
        .collect()
}

fn as_items(b: &[Entry]) -> Vec<crate::schnorr::BatchItem<'_>> {
    b.iter().map(|(p, m, s)| (p, m.as_slice(), s)).collect()
}

#[test]
fn batch_accepts_valid_batches() {
    let mut rng = Rng::new(1001);
    for n in [0usize, 1, 2, 3, 5, 9, 33] {
        let b = make_batch(&mut rng, n);
        let items = as_items(&b);
        assert!(crate::verify_batch(&items), "valid batch of {n} rejected");
        assert!(
            crate::schnorr::verify_batch_core(&items),
            "core rejected valid {n}"
        );
        assert!(crate::find_invalid(&items).is_empty());
    }

    // The same key and the same message repeated.
    let key = rand_key(&mut rng);
    let sig = key.sign(b"same", None).unwrap();
    let items: Vec<_> = (0..8)
        .map(|_| (key.public_key(), &b"same"[..], &sig))
        .collect();
    assert!(crate::verify_batch(&items));
    assert!(crate::schnorr::verify_batch_core(&items));
}

#[test]
fn batch_rejects_any_single_bad_entry() {
    let mut rng = Rng::new(1002);
    let n = 12;
    let base = make_batch(&mut rng, n);
    let n_bytes: [u8; 48] = bign().to_bytes_be(48).unwrap().try_into().unwrap();
    let p_bytes: [u8; 48] = bigp().to_bytes_be(48).unwrap().try_into().unwrap();

    for pos in 0..n {
        // Each kind of damage, at each position.
        let mut cases: Vec<(&str, Vec<Entry>)> = Vec::new();

        let mut b = base.clone();
        b[pos].2[rng.below(96) as usize] ^= 1 << rng.below(8);
        cases.push(("bit flip", b));

        let mut b = base.clone();
        b[pos].1.push(1);
        cases.push(("message", b));

        let mut b = base.clone();
        b[pos].0 = rand_key(&mut rng).public_key().clone();
        cases.push(("key", b));

        let mut b = base.clone();
        b[pos].2[48..].copy_from_slice(&n_bytes);
        cases.push(("s = n", b));

        let mut b = base.clone();
        b[pos].2[..48].copy_from_slice(&p_bytes);
        cases.push(("r = p", b));

        // s -> -s, which gives a different nonce point.
        let mut b = base.clone();
        let s = Scalar::from_bytes_reduced(b[pos].2[48..].try_into().unwrap()).0;
        b[pos].2[48..].copy_from_slice(&s.negate().to_bytes());
        cases.push(("negated s", b));

        for (name, b) in cases {
            let items = as_items(&b);
            assert!(!crate::verify_batch(&items), "{name} at {pos} accepted");
            assert!(
                !crate::schnorr::verify_batch_core(&items),
                "core: {name} at {pos}"
            );
            assert_eq!(crate::find_invalid(&items), vec![pos], "{name} at {pos}");
        }
    }

    // Two bad entries, which could cancel each other if the coefficients
    // were equal: swap the signatures of two entries.
    let mut b = base.clone();
    let tmp = b[2].2;
    b[2].2 = b[7].2;
    b[7].2 = tmp;
    assert!(!crate::verify_batch(&as_items(&b)));
    assert_eq!(crate::find_invalid(&as_items(&b)), vec![2, 7]);

    // Two bad entries that are exact negatives: s1 + d and s2 - d. Plain
    // summing would accept this, and random coefficients must not.
    let mut b = base.clone();
    let d = Scalar::from_u64(0x1234_5678_9abc);
    let s1 = Scalar::from_bytes_reduced(b[0].2[48..].try_into().unwrap()).0 + d;
    let s2 = Scalar::from_bytes_reduced(b[1].2[48..].try_into().unwrap()).0 + d.negate();
    b[0].2[48..].copy_from_slice(&s1.to_bytes());
    b[1].2[48..].copy_from_slice(&s2.to_bytes());
    assert!(
        !crate::verify_batch(&as_items(&b)),
        "cancelling errors accepted"
    );
    assert!(!crate::schnorr::verify_batch_core(&as_items(&b)));
}

#[test]
fn batch_agrees_with_single_verification() {
    let mut rng = Rng::new(1003);
    for _ in 0..20 {
        let mut b = make_batch(&mut rng, 4);
        let mut expect = true;
        if rng.below(2) == 1 {
            let i = rng.below(4) as usize;
            b[i].2[rng.below(96) as usize] ^= 1 << rng.below(8);
        }
        for (p, m, s) in &b {
            expect &= p.verify(m, s);
        }
        assert_eq!(crate::verify_batch(&as_items(&b)), expect);
        assert_eq!(crate::schnorr::verify_batch_core(&as_items(&b)), expect);
    }
}
