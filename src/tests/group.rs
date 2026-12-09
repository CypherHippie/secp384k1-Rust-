use curvesearch::bigint::BigInt;
use curvesearch::{Curve, Point};

use super::*;
use crate::ecmult::*;
use crate::group::*;

fn oracle() -> Curve {
    Curve::new(bigp(), BigInt::from_u64(CURVE_B))
}

fn oracle_point(p: &AffinePoint) -> Point {
    if p.infinity {
        return Point::infinity();
    }
    Point::affine(field_big(&p.x.normalize()), field_big(&p.y.normalize()))
}

fn check_point(name: &str, got: &JacobianPoint, want: &Point) {
    let aff = got.to_affine();
    assert_eq!(aff.infinity, want.is_infinity(), "{name}: infinity flag");
    if aff.infinity {
        return;
    }
    assert!(aff.is_on_curve(), "{name}: off the curve");
    let (wx, wy) = oracle().to_affine(want);
    assert_eq!(field_big(&aff.x), wx, "{name}: x");
    assert_eq!(field_big(&aff.y), wy, "{name}: y");
}

fn rand_scalar(rng: &mut Rng) -> (Scalar, BigInt) {
    let k = rng.big_below(&bign());
    (Scalar::from_limbs(big_to_limbs(&k)), k)
}

#[test]
fn constants_are_rederived() {
    let g = generator();
    assert!(g.is_on_curve());

    // The package constants must match an independent derivation.
    let cv = oracle();
    let og = cv.generator();
    let (ox, oy) = cv.to_affine(&og);
    assert_eq!(field_big(&g.x), ox);
    assert_eq!(field_big(&g.y), oy);

    let glv = cv.derive_glv(&bign(), &og).unwrap();
    assert_eq!(field_big(&ENDO_BETA), glv.beta);
    assert_eq!(scalar_big(&ENDO_LAMBDA), glv.lambda);
    let neg_ay = glv.a[1].neg();
    assert_eq!(scalar_big(&ENDO_NEG_AY), neg_ay);
    assert_eq!(scalar_big(&ENDO_BY), glv.b[1]);

    let round = |num: &BigInt| {
        let t = num.shl(577).add(&bign());
        t.quo_rem(&bign().shl(1)).0
    };
    assert_eq!(limbs_to_big(&ENDO_G1), round(&glv.b[1]));
    assert_eq!(limbs_to_big(&ENDO_G2), round(&neg_ay));
}

#[test]
fn group_law() {
    let mut rng = Rng::new(5);
    let cv = oracle();
    let g = generator();
    let og = oracle_point(&g);
    let inf = JacobianPoint::INFINITY;

    for _ in 0..12 {
        let (s1, k1) = rand_scalar(&mut rng);
        let (s2, k2) = rand_scalar(&mut rng);
        let (o1, o2) = (cv.mul(&k1, &og), cv.mul(&k2, &og));
        let (p1, p2) = (scalar_base_mult(&s1), scalar_base_mult(&s2));
        let (a1, a2) = (p1.to_affine(), p2.to_affine());
        check_point("base mult", &p1, &o1);

        check_point("add", &p1.add(&p2), &cv.add(&o1, &o2));
        check_point("add affine", &p1.add_affine(&a2), &cv.add(&o1, &o2));
        check_point("double", &p1.double(), &cv.double(&o1));
        check_point("add self", &p1.add(&p1), &cv.double(&o1));
        check_point("add affine self", &p1.add_affine(&a1), &cv.double(&o1));
        check_point(
            "add negation",
            &p1.add_affine(&a1.negate()),
            &Point::infinity(),
        );
        check_point("add infinity", &p1.add(&inf), &o1);
        check_point("infinity add", &inf.add_affine(&a1), &o1);
        check_point("infinity double", &inf.double(), &Point::infinity());
    }
}

/// Verifies one decomposition and returns the larger bit length.
fn split_check(k: &Scalar) -> usize {
    let (k1, k2, neg1, neg2) = split_lambda(k);
    let (mut b1, mut b2) = (scalar_big(&k1), scalar_big(&k2));
    if neg1 {
        b1 = b1.neg();
    }
    if neg2 {
        b2 = b2.neg();
    }
    let sum = b2.mul(&scalar_big(&ENDO_LAMBDA)).add(&b1).modulo(&bign());
    assert_eq!(
        sum,
        scalar_big(k),
        "split of {:?} does not recombine",
        scalar_big(k)
    );
    k1.bit_len().max(k2.bit_len())
}

#[test]
fn split_lambda_bound() {
    let mut rng = Rng::new(6);
    let n = bign();
    let mut worst = 0;
    let mut cases = vec![
        Scalar::ZERO,
        Scalar::ONE,
        Scalar::from_limbs(big_to_limbs(&n.sub_u64(1))),
        Scalar::from_limbs(big_to_limbs(&n.shr(1))),
        ENDO_LAMBDA,
        ENDO_LAMBDA.negate(),
    ];
    for _ in 0..4000 {
        cases.push(Scalar::from_limbs(big_to_limbs(&rng.big_below(&n))));
    }
    for k in &cases {
        worst = worst.max(split_check(k));
    }
    // The bound proven in the comment on split_lambda.
    assert!(worst <= 192, "split halves reach {worst} bits");
}

#[test]
fn scalar_mult_agrees_with_oracle() {
    let mut rng = Rng::new(7);
    let cv = oracle();
    let g = generator();
    let og = oracle_point(&g);

    for i in 0..14 {
        let (a, ab) = rand_scalar(&mut rng);
        let (b, bb) = rand_scalar(&mut rng);

        // Use a varying point, including G itself.
        let (ps, pk) = if i % 5 == 0 {
            (Scalar::ONE, BigInt::one())
        } else {
            rand_scalar(&mut rng)
        };
        let op = cv.mul(&pk, &og);
        let p = scalar_base_mult(&ps).to_affine();

        let want = cv.mul(&ab, &op);
        check_point("scalar_mult", &scalar_mult(&a, &p), &want);
        check_point("scalar_mult_plain", &scalar_mult_plain(&a, &p), &want);
        check_point("scalar_base_mult", &scalar_base_mult(&a), &cv.mul(&ab, &og));
        check_point(
            "double_scalar_mult",
            &double_scalar_mult(Some(&a), &p, Some(&b)),
            &cv.add(&want, &cv.mul(&bb, &og)),
        );
        check_point(
            "double_scalar_mult no a",
            &double_scalar_mult(None, &p, Some(&b)),
            &cv.mul(&bb, &og),
        );
        check_point(
            "double_scalar_mult zero b",
            &double_scalar_mult(Some(&a), &p, Some(&Scalar::ZERO)),
            &want,
        );
    }
}

#[test]
fn scalar_mult_edge_scalars() {
    let cv = oracle();
    let g = generator();
    let og = oracle_point(&g);
    let n = bign();
    let p = scalar_base_mult(&Scalar::from_u64(12345)).to_affine();
    let op = cv.mul(&BigInt::from_u64(12345), &og);

    for k in [
        BigInt::one(),
        BigInt::from_u64(2),
        BigInt::from_u64(15),
        BigInt::from_u64(16),
        n.sub_u64(1),
        n.sub_u64(2),
        n.shr(1),
        BigInt::one().shl(383),
        BigInt::one().shl(192).sub_u64(1),
    ] {
        let s = Scalar::from_limbs(big_to_limbs(&k));
        check_point("edge mult", &scalar_mult(&s, &p), &cv.mul(&k, &op));
        check_point("edge base", &scalar_base_mult(&s), &cv.mul(&k, &og));
    }
    // n*P is the identity, and zero gives the identity.
    check_point("zero", &scalar_mult(&Scalar::ZERO, &p), &Point::infinity());
    check_point(
        "(n-1)P + P",
        &scalar_mult(&Scalar::ONE.negate(), &p).add_affine(&p),
        &Point::infinity(),
    );
}

/// Scaling x by beta must multiply by lambda.
#[test]
fn endomorphism() {
    let g = generator();
    let got = scalar_mult(&ENDO_LAMBDA, &g).to_affine();
    let want = AffinePoint {
        x: (g.x * ENDO_BETA).normalize(),
        y: g.y,
        infinity: false,
    };
    assert!(got == want, "lambda*G != (beta*Gx, Gy)");
}

/// The wNAF digits must be odd, bounded, separated by w-1 zeros, and sum to
/// the scalar.
#[test]
fn wnaf_properties() {
    let mut rng = Rng::new(8);
    let n = bign();
    for w in [5u32, 13] {
        for i in 0..300 {
            let k = if i == 0 {
                Scalar::from_limbs(big_to_limbs(&n.sub_u64(1)))
            } else if i < 100 {
                Scalar::from_limbs(big_to_limbs(&rng.big_below(&BigInt::one().shl(192))))
            } else {
                Scalar::from_limbs(big_to_limbs(&rng.big_below(&n)))
            };
            let mut naf = [0i16; WNAF_LEN];
            let len = wnaf(&mut naf, &k, w);

            let mut sum = BigInt::zero();
            let mut last_nonzero: Option<usize> = None;
            for (bit, &d) in naf.iter().enumerate().take(len) {
                if d == 0 {
                    continue;
                }
                assert!(d % 2 != 0 && (d as i32).abs() < 1 << (w - 1));
                if let Some(prev) = last_nonzero {
                    assert!(bit - prev >= w as usize, "digits too close");
                }
                last_nonzero = Some(bit);
                sum = sum.add(&BigInt::from_i64(d as i64).shl(bit));
            }
            assert_eq!(sum, scalar_big(&k));
            assert!(naf[len.min(WNAF_LEN)..].iter().all(|&d| d == 0));
        }
    }
}

#[test]
fn affine_points() {
    let g = generator();
    assert!(g.is_on_curve());
    assert!(AffinePoint::new(g.x, g.y).is_some());
    assert!(AffinePoint::new(g.x, g.y + FieldVal::ONE).is_none());
    assert!(AffinePoint::INFINITY.is_on_curve());
    assert!(g.negate().is_on_curve());

    // lift_x returns the requested parity and round-trips.
    for odd in [false, true] {
        let p = AffinePoint::lift_x(&g.x, odd).unwrap();
        assert_eq!(p.y.is_odd(), odd);
        assert!(p.is_on_curve());
    }
    assert!(AffinePoint::lift_x(&g.x, g.y.is_odd()).unwrap() == g);

    // Some x has no point. Find one instead of assuming it.
    let mut found = false;
    for x in 0..100u64 {
        if AffinePoint::lift_x(&FieldVal::from_u64(x), false).is_none() {
            found = true;
            break;
        }
    }
    assert!(found);
}

/// Points can only enter the public API through checked constructors.
#[test]
fn checked_constructors_reject_bad_points() {
    let g = generator();
    assert!(AffinePoint::new(g.x(), g.y()).is_some());
    assert!(AffinePoint::new(g.x(), g.y() + FieldVal::ONE).is_none());
    assert!(AffinePoint::INFINITY.is_infinity());
    assert!(!g.is_infinity());
    assert!(JacobianPoint::INFINITY.is_infinity());
}

/// `mul_int` refuses a multiplier outside its documented range in release
/// builds too.
#[test]
#[should_panic(expected = "out of range")]
fn mul_int_rejects_large_multiplier() {
    let _ = FieldVal::ONE.mul_int((1 << 36) + 1);
}
