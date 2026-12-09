use curvesearch::bigint::BigInt;
use curvesearch::{Curve, Point};

use super::*;
use crate::group::*;
use crate::msm::*;

fn oracle() -> Curve {
    Curve::new(bigp(), BigInt::from_u64(CURVE_B))
}

fn oracle_point(p: &AffinePoint) -> Point {
    Point::affine(field_big(&p.x.normalize()), field_big(&p.y.normalize()))
}

/// The sum computed by the big-integer oracle alone.
fn oracle_sum(scalars: &[Scalar], points: &[AffinePoint]) -> Point {
    let cv = oracle();
    let mut acc = Point::infinity();
    for (k, p) in scalars.iter().zip(points) {
        if p.infinity || k.is_zero() {
            continue;
        }
        acc = cv.add(&acc, &cv.mul(&scalar_big(k), &oracle_point(p)));
    }
    acc
}

fn check(name: &str, got: &JacobianPoint, want: &Point) {
    let aff = got.to_affine();
    assert_eq!(aff.infinity, want.is_infinity(), "{name}: infinity flag");
    if !aff.infinity {
        let (wx, wy) = oracle().to_affine(want);
        assert_eq!(field_big(&aff.x), wx, "{name}: x");
        assert_eq!(field_big(&aff.y), wy, "{name}: y");
    }
}

fn random_input(rng: &mut Rng, n: usize) -> (Vec<Scalar>, Vec<AffinePoint>) {
    let mut ks = Vec::new();
    let mut ps = Vec::new();
    for _ in 0..n {
        let k = Scalar::from_limbs(big_to_limbs(&rng.big_below(&bign())));
        let d = Scalar::from_limbs(big_to_limbs(&rng.big_below(&bign())));
        ks.push(k);
        ps.push(crate::ecmult::scalar_base_mult(&d).to_affine());
    }
    (ks, ps)
}

#[test]
fn msm_agrees_with_oracle_at_every_window() {
    let mut rng = Rng::new(901);
    for n in [1usize, 2, 3, 7, 20] {
        let (ks, ps) = random_input(&mut rng, n);
        let want = oracle_sum(&ks, &ps);
        for c in 1..=9 {
            check(
                &format!("n={n} c={c}"),
                &multi_scalar_mult_with_window(&ks, &ps, c),
                &want,
            );
        }
        check(
            &format!("n={n} default"),
            &multi_scalar_mult(&ks, &ps),
            &want,
        );
        check(
            &format!("n={n} simple"),
            &multi_scalar_mult_simple(&ks, &ps),
            &want,
        );
    }
}

#[test]
fn msm_agrees_at_default_window_sizes() {
    let mut rng = Rng::new(902);
    for n in [8usize, 30, 100, 260] {
        let (ks, ps) = random_input(&mut rng, n);
        let simple = multi_scalar_mult_simple(&ks, &ps).to_affine();
        let got = multi_scalar_mult(&ks, &ps).to_affine();
        assert!(simple == got, "n={n}");
    }
}

#[test]
fn msm_edge_cases() {
    let mut rng = Rng::new(903);
    let (mut ks, mut ps) = random_input(&mut rng, 12);

    // Zero scalars, infinity points, repeated points, a point and its
    // negation, the largest scalars, and equal scalars.
    ks[0] = Scalar::ZERO;
    ps[1] = AffinePoint::INFINITY;
    ps[2] = ps[3];
    ps[4] = ps[3].negate();
    ks[5] = Scalar::ONE.negate();
    ks[6] = Scalar::ONE;
    ks[7] = Scalar::ONE.negate();
    ps[7] = ps[6];
    ks[8] = ks[9];
    ps[8] = ps[9];
    ks[10] = Scalar::from_u64(2);
    ks[11] = Scalar::from_u64(u64::MAX);
    let want = oracle_sum(&ks, &ps);
    for c in [0usize, 1, 2, 3, 5, 8] {
        check(
            &format!("edge c={c}"),
            &multi_scalar_mult_with_window(&ks, &ps, c),
            &want,
        );
    }

    // Empty and all-zero inputs give the identity, and k*P + (-k)*P too.
    assert!(multi_scalar_mult(&[], &[]).to_affine().infinity);
    let z = vec![Scalar::ZERO; 9];
    let pz = vec![crate::group::generator(); 9];
    assert!(multi_scalar_mult(&z, &pz).to_affine().infinity);
    let g = generator();
    let k = Scalar::from_u64(987654321);
    let ks: Vec<Scalar> = (0..5).flat_map(|_| [k, k.negate()]).collect();
    let ps = vec![g; 10];
    assert!(
        multi_scalar_mult_with_window(&ks, &ps, 3)
            .to_affine()
            .infinity
    );
}

#[test]
fn msm_sum_of_generator_multiples() {
    // sum(k_i) * G, so the expected value needs no point arithmetic.
    let mut rng = Rng::new(904);
    let g = generator();
    let ks: Vec<Scalar> = (0..40)
        .map(|_| Scalar::from_limbs(big_to_limbs(&rng.big_below(&bign()))))
        .collect();
    let total = ks.iter().fold(Scalar::ZERO, |a, k| a + *k);
    let got = multi_scalar_mult(&ks, &vec![g; 40]).to_affine();
    assert!(got == crate::ecmult::scalar_base_mult(&total).to_affine());
}
