use curvesearch::bigint::BigInt;

use super::*;
use crate::field::{reduce, FIELD_C};
use crate::scalar::{SCALAR_D, SCALAR_HALF_N, SCALAR_N};

/// Raw 384-bit values that stress the weak reduction: the values around `p`
/// and `2^384`, sparse and dense limb patterns, and random values.
fn field_cases(rng: &mut Rng, random: usize) -> Vec<FieldVal> {
    let p = bigp();
    let max = BigInt::one().shl(384);
    let mut raw = vec![
        BigInt::zero(),
        BigInt::one(),
        BigInt::from_u64(2),
        BigInt::from_u64(FIELD_C),
        p.sub_u64(1),
        p.clone(),
        p.add_u64(1),
        max.sub_u64(1),
        max.sub_u64(2),
        BigInt::one().shl(383),
        BigInt::one().shl(192).sub_u64(1),
    ];
    for _ in 0..random {
        raw.push(rng.big_below(&max));
    }
    // Limbs that are all zeros or all ones exercise the carry chains.
    for _ in 0..random {
        let mut n = [0u64; 6];
        for l in n.iter_mut() {
            if rng.below(2) == 0 {
                *l = u64::MAX;
            }
        }
        raw.push(limbs_to_big(&n));
    }
    raw.iter()
        .map(|v| FieldVal::from_limbs(big_to_limbs(v)))
        .collect()
}

fn check_field(name: &str, got: &FieldVal, want: &BigInt) {
    let p = bigp();
    let want = want.modulo(&p);
    assert_eq!(field_big(got).modulo(&p), want, "{name}");
    let norm = got.normalize();
    assert_eq!(field_big(&norm), want, "{name}: normalize");
}

#[test]
fn field_arithmetic() {
    let mut rng = Rng::new(1);
    let p = bigp();
    let cases = field_cases(&mut rng, 25);

    for a in &cases {
        let ab = field_big(a);
        check_field("square", &a.square(), &ab.mul(&ab));
        check_field("negate", &a.negate(), &ab.neg());
        check_field("double", &a.double(), &ab.shl(1));
        for k in [0u64, 1, 3, 8, (1 << 36) - 1] {
            check_field("mul_int", &a.mul_int(k), &ab.mul_u64(k));
        }

        let want_inv = ab.mod_inverse(&p).unwrap_or_default();
        check_field("inverse", &a.inverse(), &want_inv);

        let want_bytes = ab.modulo(&p).to_bytes_be(48).unwrap();
        assert_eq!(a.to_bytes().to_vec(), want_bytes);

        for b in &cases {
            let bb = field_big(b);
            check_field("mul", &(a * b), &ab.mul(&bb));
            check_field("add", &(a + b), &ab.add(&bb));
            check_field("sub", &(a - b), &ab.sub(&bb));
            assert_eq!(a == b, ab.modulo(&p) == bb.modulo(&p));
        }
    }
}

#[test]
fn field_sqrt() {
    let mut rng = Rng::new(2);
    let p = bigp();
    let mut squares = 0;
    for a in field_cases(&mut rng, 40) {
        let ab = field_big(&a).modulo(&p);
        let want = ab.mod_sqrt(&p);
        let got = a.sqrt();
        assert_eq!(got.is_some(), want.is_some(), "sqrt({ab:?})");
        if let Some(r) = got {
            squares += 1;
            check_field("sqrt^2", &r.square(), &ab);
        }
    }
    assert!(squares >= 20, "only {squares} squares tested");
}

#[test]
fn field_constants_and_fermat() {
    assert_eq!(limbs_to_big(&crate::field::FIELD_P), bigp());
    let mut rng = Rng::new(3);
    for a in field_cases(&mut rng, 10) {
        let want = if a.is_zero() {
            FieldVal::ZERO
        } else {
            a.inverse()
        };
        assert!(a.inverse_fermat() == want || a.is_zero());
        assert!(a.inverse_var() == a.inverse());
    }
}

fn scalar_cases(rng: &mut Rng, random: usize) -> Vec<Scalar> {
    let n = bign();
    let mut raw = vec![
        BigInt::zero(),
        BigInt::one(),
        BigInt::from_u64(2),
        n.sub_u64(1),
        n.sub_u64(2),
        n.shr(1),
        n.shr(1).add_u64(1),
        BigInt::one().shl(383),
        BigInt::one().shl(192),
        scalar_big(&crate::ecmult::ENDO_LAMBDA),
    ];
    for _ in 0..random {
        raw.push(rng.big_below(&n));
    }
    raw.iter()
        .map(|v| Scalar::from_limbs(big_to_limbs(v)))
        .collect()
}

fn check_scalar(name: &str, got: &Scalar, want: &BigInt) {
    let want = want.modulo(&bign());
    assert_eq!(scalar_big(got), want, "{name}");
}

#[test]
fn scalar_arithmetic() {
    let mut rng = Rng::new(3);
    let n = bign();
    let cases = scalar_cases(&mut rng, 25);

    for a in &cases {
        let ab = scalar_big(a);
        check_scalar("square", &a.square(), &ab.mul(&ab));
        check_scalar("negate", &a.negate(), &ab.neg());
        let want_inv = ab.mod_inverse(&n).unwrap_or_default();
        check_scalar("inverse", &a.inverse(), &want_inv);
        assert_eq!(a.is_high(), ab > n.shr(1), "is_high({ab:?})");

        for b in &cases {
            let bb = scalar_big(b);
            check_scalar("mul", &(a * b), &ab.mul(&bb));
            check_scalar("add", &(a + b), &ab.add(&bb));
            check_scalar("sub", &(a - b), &ab.sub(&bb));
            assert_eq!(a == b, ab == bb);
        }
    }
}

/// Feeds the reduction 768-bit inputs that a product of two reduced scalars
/// cannot reach, including the all-ones value.
#[test]
fn scalar_reduce_wide() {
    let mut rng = Rng::new(4);
    for i in 0..1500 {
        let mut w = [0u64; 12];
        for l in w.iter_mut() {
            *l = match rng.below(4) {
                0 => u64::MAX,
                1 => 0,
                _ => rng.u64(),
            };
        }
        if i == 0 {
            w = [u64::MAX; 12];
        }
        check_scalar("reduce_wide", &Scalar::reduce_wide(&w), &limbs_to_big(&w));
    }

    // Every pattern of all-zero and all-one limbs, which covers the largest
    // carries each folding round can see.
    for pattern in 0..1u32 << 12 {
        let mut w = [0u64; 12];
        for (j, l) in w.iter_mut().enumerate() {
            if pattern >> j & 1 == 1 {
                *l = u64::MAX;
            }
        }
        check_scalar(
            "reduce_wide pattern",
            &Scalar::reduce_wide(&w),
            &limbs_to_big(&w),
        );
    }
}

#[test]
fn set_bytes_boundaries() {
    let (n, p) = (bign(), bigp());
    let max = BigInt::one().shl(384).sub_u64(1);
    for v in [
        BigInt::zero(),
        n.sub_u64(1),
        n.clone(),
        p.sub_u64(1),
        p.clone(),
        max,
    ] {
        let b: [u8; 48] = v.to_bytes_be(48).unwrap().try_into().unwrap();

        let (s, ok) = Scalar::from_bytes_reduced(&b);
        check_scalar("scalar from_bytes", &s, &v);
        assert_eq!(ok, v < n);
        assert_eq!(Scalar::from_bytes(&b).is_some(), v < n);
        if ok {
            assert_eq!(s.to_bytes(), b);
        }

        let (f, ok) = FieldVal::from_bytes_reduced(&b);
        check_field("field from_bytes", &f, &v);
        assert_eq!(ok, v < p);
        assert_eq!(FieldVal::from_bytes(&b).is_some(), v < p);
    }
}

#[test]
fn scalar_constants() {
    let n = bign();
    assert_eq!(limbs_to_big(&SCALAR_N), n);
    assert_eq!(limbs_to_big(&SCALAR_D), BigInt::one().shl(384).sub(&n));
    assert_eq!(limbs_to_big(&SCALAR_HALF_N), n.shr(1));
}

/// The wide product feeding `reduce` must reproduce `a*b mod p` for the
/// fused and the split squaring alike.
#[test]
fn square_matches_multiply() {
    let mut rng = Rng::new(71);
    for a in field_cases(&mut rng, 500) {
        let mut wide = [0u64; 12];
        crate::field::sqr6(&mut wide, &a.n);
        let mut split = [0u64; 6];
        reduce(&mut split, &wide);
        assert!(FieldVal::from_limbs(split) == a * a);
        assert_eq!(a.square().n, split);
    }
}
