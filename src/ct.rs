//! The secret-handling path: a fixed-base multiplication whose sequence of
//! field operations and memory accesses does not depend on the scalar.
//!
//! It is built from three pieces, each of which removes a class of
//! secret-dependent behaviour instead of patching around it:
//!
//! - Complete addition formulas (Renes, Costello and Batina, 2016). One
//!   formula covers every pair of inputs, the identity and doubling
//!   included, so there are no special cases to branch on.
//! - Table lookups that read every entry and keep one by masking.
//! - Field and scalar arithmetic that is already branch-free, including the
//!   fixed-length safegcd inverse in [`crate::modinv`].
//!
//! Neither Rust nor LLVM promises to keep this code branch-free. Valgrind
//! memcheck found LLVM branching on a secret-derived sign in the inverse once
//! (now fixed), so the check has to be repeated for every compiler and target.
//! Masks go through [`crate::arith::barrier`] to
//! discourage the optimizer from turning them back into branches. Treat the
//! code as written to be constant time, not as verified to be.

use crate::arith::ct_eq;
use crate::ecmult::{tables, BASE_DIGITS, BASE_ROWS};
use crate::field::FieldVal;
use crate::group::{AffinePoint, CURVE_B};
use crate::scalar::Scalar;
use crate::zeroize::Zeroize;

/// `3*b`, the constant in the complete formulas.
const CURVE_B3: u64 = 3 * CURVE_B;

/// A point in homogeneous projective coordinates: `(X : Y : Z)` stands for
/// the affine point `(X/Z, Y/Z)`, and `(0 : 1 : 0)` is the identity.
#[derive(Clone, Copy)]
pub(crate) struct ProjPoint {
    pub(crate) x: FieldVal,
    pub(crate) y: FieldVal,
    pub(crate) z: FieldVal,
}

impl Zeroize for ProjPoint {
    fn zeroize(&mut self) {
        self.x.zeroize();
        self.y.zeroize();
        self.z.zeroize();
    }
}

impl ProjPoint {
    /// The identity, `(0 : 1 : 0)`.
    pub(crate) const IDENTITY: ProjPoint = ProjPoint {
        x: FieldVal::ZERO,
        y: FieldVal::ONE,
        z: FieldVal::ZERO,
    };

    /// Sets `self = self + q` for an affine `q` that is not the identity. It
    /// is algorithm 8 of Renes-Costello-Batina, and is valid for every
    /// `self`, including the identity and `self = q`.
    pub(crate) fn add_mixed_complete(&mut self, q: &AffinePoint) {
        let p = *self;

        let mut t0 = p.x * q.x;
        let mut t1 = p.y * q.y;
        let mut t3 = q.x + q.y;
        let mut t4 = p.x + p.y;
        t3 = t3 * t4;
        t4 = t0 + t1;
        t3 = t3 - t4;
        t4 = q.y * p.z;
        t4 = t4 + p.y;
        let mut y3 = q.x * p.z;
        y3 = y3 + p.x;
        let mut x3 = t0 + t0;
        t0 = x3 + t0;
        let mut t2 = p.z.mul_int(CURVE_B3);
        let mut z3 = t1 + t2;
        t1 = t1 - t2;
        y3 = y3.mul_int(CURVE_B3);
        x3 = t4 * y3;
        t2 = t3 * t1;
        x3 = t2 - x3;
        y3 = y3 * t0;
        t1 = t1 * z3;
        y3 = t1 + y3;
        t0 = t0 * t3;
        z3 = z3 * t4;
        z3 = z3 + t0;

        self.x = x3;
        self.y = y3;
        self.z = z3;
    }
}

/// Sets the entry for digit `d` from one row of the fixed-base table,
/// reading every entry. For `d = 0` the result is the all-zero value, which
/// is not a point.
fn base_lookup(row: &[AffinePoint; BASE_DIGITS], d: u64) -> AffinePoint {
    let mut x = [0u64; 6];
    let mut y = [0u64; 6];
    for (j, e) in row.iter().enumerate() {
        let mask = ct_eq(j as u64 + 1, d);
        for i in 0..6 {
            x[i] |= e.x.n[i] & mask;
            y[i] |= e.y.n[i] & mask;
        }
    }
    AffinePoint {
        x: FieldVal::from_limbs(x),
        y: FieldVal::from_limbs(y),
        infinity: false,
    }
}

/// Runs the 96 masked-lookup additions of `k*G` on top of `acc` and converts
/// the sum to affine. The flag is false when the sum is the identity.
fn base_mult_from(k: &Scalar, mut acc: ProjPoint) -> (AffinePoint, bool) {
    let t = tables();

    for i in 0..BASE_ROWS {
        let d = k.n[i / 16] >> ((i % 16) * 4) & 0xf;

        let mut entry = base_lookup(&t.base[i], d);

        // Add unconditionally, then keep the sum only for a nonzero digit.
        // For a zero digit the entry is (0, 0) and the sum is thrown away.
        let mut sum = acc;
        sum.add_mixed_complete(&entry);

        let keep = !ct_eq(d, 0);
        acc.x.select_assign(&sum.x, keep);
        acc.y.select_assign(&sum.y, keep);
        acc.z.select_assign(&sum.z, keep);

        entry.x.zeroize();
        entry.y.zeroize();
        sum.zeroize();
    }

    // Z is zero exactly for the identity, and the constant-time inverse maps
    // zero to zero, so the conversion needs no branch either.
    let zi = acc.z.inverse();
    let r = AffinePoint {
        x: (acc.x * zi).normalize(),
        y: (acc.y * zi).normalize(),
        infinity: false,
    };
    let ok = !acc.z.is_zero();
    acc.zeroize();
    (r, ok)
}

/// Returns `k*G` in affine coordinates without branching on `k` or indexing
/// memory by it. The flag is false when `k` is zero, in which case the result
/// is the identity and has no affine form. The point returned then is
/// meaningless.
pub(crate) fn scalar_base_mult_ct(k: &Scalar) -> (AffinePoint, bool) {
    base_mult_from(k, ProjPoint::IDENTITY)
}

/// Replaces a zero randomizer by one, so that a degenerate draw cannot zero
/// the accumulator. A zero draw has probability about `2^-384`.
fn nonzero_randomizer(mut z: FieldVal) -> FieldVal {
    let zero = crate::arith::mask_from_bit(z.is_zero() as u64);
    z.select_assign(&FieldVal::ONE, zero);
    z
}

/// A scalar blinding context for [`scalar_base_mult_blinded`].
///
/// It holds a random scalar `b` and the point `-b*G`. A blinded
/// multiplication computes `(k + b)*G + (-b*G)`: the 96 table additions then
/// run over the scalar `k + b`, which is uniformly random whatever `k` is,
/// and the unblinding costs one extra addition at the start. This is the
/// scheme of libsecp256k1's `secp256k1_ecmult_gen_blind`.
///
/// The context is secret. It is wiped on drop, is not `Clone`, and its
/// `Debug` output is a placeholder. Call [`Blinding::reblind`] now and then,
/// since a fixed `b` gives an observer repeated looks at the same
/// intermediate values.
pub struct Blinding {
    pub(crate) b: Scalar,
    neg_bg: AffinePoint,
}

impl core::fmt::Debug for Blinding {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Blinding").finish_non_exhaustive()
    }
}

impl Drop for Blinding {
    fn drop(&mut self) {
        self.b.zeroize();
        self.neg_bg.x.zeroize();
        self.neg_bg.y.zeroize();
    }
}

/// Derives a nonzero scalar from the seed, a tag and a counter.
fn blind_scalar(seed: &[u8; 48], extra: &[u8]) -> Scalar {
    for ctr in 0u8..=255 {
        let mut h = crate::sha384::Sha384::new();
        h.update(b"secp384k1/blind");
        h.update(&[ctr]);
        h.update(seed);
        h.update(extra);
        let mut d = h.finalize();
        let (s, _) = Scalar::from_bytes_reduced(&d);
        d.zeroize();
        if !s.is_zero() {
            return s;
        }
    }
    unreachable!("256 consecutive zero scalars")
}

impl Blinding {
    /// Builds a context from 48 bytes of entropy. The seed should come from
    /// the operating system's random number generator. With a guessable seed
    /// the blinding does nothing, and signing still works.
    pub fn new(seed: &[u8; 48]) -> Blinding {
        let b = blind_scalar(seed, &[]);
        // The multiplication here is unblinded, but `b` is random and
        // independent of any key, so what it leaks is worthless.
        let (bg, _) = scalar_base_mult_ct(&b);
        Blinding {
            neg_bg: bg.negate(),
            b,
        }
    }

    /// Replaces the blinding with a fresh one derived from the seed and the
    /// old blinding. The new `b*G` is computed under the old blinding, so no
    /// unblinded multiplication is made after construction.
    pub fn reblind(&mut self, seed: &[u8; 48]) {
        let mut old = self.b.to_bytes();
        let mut b = blind_scalar(seed, &old);
        old.zeroize();

        let z = nonzero_randomizer(
            FieldVal::from_bytes_reduced(&{
                let mut h = crate::sha384::Sha384::new();
                h.update(b"secp384k1/blind-z");
                h.update(seed);
                h.finalize()
            })
            .0,
        );
        let (bg, _) = scalar_base_mult_blinded(&b, self, &z);
        self.b.zeroize();
        self.b = b;
        self.neg_bg = bg.negate();
        b.zeroize();
    }
}

/// Returns `k*G` like [`scalar_base_mult_ct`], with the scalar blinded by
/// `blind` and the accumulator's projective representation scaled by the
/// nonzero field element `z`. The result does not depend on `blind` or `z`.
/// A zero `z` is replaced by one.
pub(crate) fn scalar_base_mult_blinded(
    k: &Scalar,
    blind: &Blinding,
    z: &FieldVal,
) -> (AffinePoint, bool) {
    let z = nonzero_randomizer(*z);
    let mut kb = *k + blind.b;
    let start = ProjPoint {
        x: blind.neg_bg.x * z,
        y: blind.neg_bg.y * z,
        z,
    };
    let r = base_mult_from(&kb, start);
    kb.zeroize();
    r
}

/// Entry points for the side-channel test tools. They are not part of the
/// API and may change without notice.
#[cfg(feature = "testing-hooks")]
#[doc(hidden)]
pub mod hooks {
    use super::*;

    /// Builds a scalar from raw limbs, which need not be reduced.
    pub fn scalar_from_limbs(n: [u64; 6]) -> Scalar {
        Scalar::from_limbs(n)
    }

    /// Builds a field element from raw limbs.
    pub fn field_from_limbs(n: [u64; 6]) -> FieldVal {
        FieldVal::from_limbs(n)
    }

    /// Runs [`scalar_base_mult_ct`].
    pub fn base_mult_ct(k: &Scalar) -> (AffinePoint, bool) {
        scalar_base_mult_ct(k)
    }

    /// Runs [`scalar_base_mult_blinded`].
    pub fn base_mult_blinded(k: &Scalar, b: &Blinding, z: &FieldVal) -> (AffinePoint, bool) {
        scalar_base_mult_blinded(k, b, z)
    }
}
