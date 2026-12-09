use super::*;
use crate::field::FieldVal;
use crate::scalar::Scalar;

/// Checks both safegcd inverses against the oracle and against Fermat,
/// over the edge cases and random values.
#[test]
fn inverses() {
    let mut rng = Rng::new(11);
    let (p, n) = (bigp(), bign());

    let mut cases = Vec::new();
    for v in [0u64, 1, 2, 3] {
        cases.push(FieldVal::from_u64(v));
    }
    for _ in 0..300 {
        let b: [u8; 48] = rng.bytes();
        cases.push(FieldVal::from_bytes_reduced(&b).0);
    }
    // Small values and their negations make the divstep batches end early
    // or run long.
    for i in 0..300u64 {
        let a = FieldVal::from_u64(i);
        cases.push(if i % 2 == 1 { a.negate() } else { a });
    }
    for a in &cases {
        let v = field_big(a).modulo(&p);
        let want = v.mod_inverse(&p).unwrap_or_default();
        assert_eq!(field_big(&a.inverse_var().normalize()), want, "var {v:?}");
        assert_eq!(field_big(&a.inverse().normalize()), want, "ct {v:?}");
        if !v.is_zero() {
            assert!(a.inverse_var() == a.inverse_fermat());
        }
    }

    let mut scalars = vec![Scalar::ZERO, Scalar::ONE, Scalar::from_u64(2)];
    scalars.push(Scalar::from_limbs(big_to_limbs(&n.sub_u64(1))));
    for _ in 0..300 {
        scalars.push(Scalar::from_limbs(big_to_limbs(&rng.big_below(&n))));
    }
    for a in &scalars {
        let v = scalar_big(a);
        let want = v.mod_inverse(&n).unwrap_or_default();
        assert_eq!(scalar_big(&a.inverse_var()), want);
        assert_eq!(scalar_big(&a.inverse()), want);
        if !v.is_zero() {
            assert!(a.inverse_var() == a.inverse_fermat());
        }
    }
}
