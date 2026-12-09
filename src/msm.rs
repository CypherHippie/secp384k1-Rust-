//! Multi-scalar multiplication by Pippenger's bucket method.
//!
//! Like the rest of `ecmult`, it runs in variable time and must only see
//! public data. Its job is batch verification.
//!
//! Each pair `(k, P)` is first split with the endomorphism into
//! `k1*P + k2*(lambda*P)`, two pairs with scalars below `2^192`. Every scalar
//! is then cut into signed `c`-bit digits. For each digit position the
//! points are added into `2^(c-1)` buckets by digit magnitude, the buckets
//! are summed with the running-sum trick, and the positions are combined with
//! `c` doublings each. The cost is about `(192/c) * (m + 2^c)` additions for
//! `m` pairs after the split, against `m * 192/w` for the interleaved method,
//! so buckets win once there are enough points to fill them.

use crate::ecmult::{scalar_mult, split_lambda, ENDO_BETA};
use crate::group::{AffinePoint, JacobianPoint};
use crate::scalar::Scalar;

/// Magnitudes after the split are below `2^192`.
const SPLIT_BITS: usize = 192;

/// Below this many input pairs the plain sum of multiplications is used.
const SMALL: usize = 6;

/// Picks the digit width for `m` split pairs. The table was set by timing
/// each width for 2 to 1024 input pairs (`MSM_TUNE=1 cargo bench -- msm_c`). The
/// timings were noisy, so the boundaries are approximate. The best width is
/// near `log2(m) - 1`.
pub(crate) fn window_bits(m: usize) -> usize {
    match m {
        0..=11 => 3,
        12..=95 => 4,
        96..=383 => 6,
        384..=1535 => 7,
        1536..=3071 => 8,
        3072..=8191 => 9,
        _ => 10,
    }
}

/// Returns `sum(scalars[i] * points[i])`. It panics when the slices differ in
/// length. Zero scalars and points at infinity contribute nothing.
pub fn multi_scalar_mult(scalars: &[Scalar], points: &[AffinePoint]) -> JacobianPoint {
    assert_eq!(scalars.len(), points.len(), "length mismatch");
    if scalars.len() <= SMALL {
        return multi_scalar_mult_simple(scalars, points);
    }
    multi_scalar_mult_with_window(scalars, points, 0)
}

/// The sum of independent multiplications. It is the baseline for small
/// inputs and the reference for the tests.
#[doc(hidden)]
pub fn multi_scalar_mult_simple(scalars: &[Scalar], points: &[AffinePoint]) -> JacobianPoint {
    assert_eq!(scalars.len(), points.len(), "length mismatch");
    let mut acc = JacobianPoint::INFINITY;
    for (k, p) in scalars.iter().zip(points) {
        if k.is_zero() || p.infinity {
            continue;
        }
        acc = acc.add(&scalar_mult(k, p));
    }
    acc
}

/// Like [`multi_scalar_mult`] with the digit width fixed, for tuning. A width
/// of zero picks the default. Widths above 16 are rejected.
#[doc(hidden)]
pub fn multi_scalar_mult_with_window(
    scalars: &[Scalar],
    points: &[AffinePoint],
    window: usize,
) -> JacobianPoint {
    assert_eq!(scalars.len(), points.len(), "length mismatch");
    assert!(window <= 16, "window too wide");

    // Split every pair into at most two half-size pairs.
    let mut pts: Vec<AffinePoint> = Vec::with_capacity(2 * scalars.len());
    let mut mags: Vec<[u64; 3]> = Vec::with_capacity(2 * scalars.len());
    for (k, p) in scalars.iter().zip(points) {
        if k.is_zero() || p.infinity {
            continue;
        }
        let (k1, k2, neg1, neg2) = split_lambda(k);
        if !k1.is_zero() {
            pts.push(if neg1 { p.negate() } else { *p });
            mags.push([k1.n[0], k1.n[1], k1.n[2]]);
        }
        if !k2.is_zero() {
            let lam = AffinePoint {
                x: (p.x * ENDO_BETA).normalize(),
                y: p.y,
                infinity: false,
            };
            pts.push(if neg2 { lam.negate() } else { lam });
            mags.push([k2.n[0], k2.n[1], k2.n[2]]);
        }
    }
    if pts.is_empty() {
        return JacobianPoint::INFINITY;
    }

    let c = if window == 0 {
        window_bits(pts.len())
    } else {
        window
    };
    let nwin = (SPLIT_BITS + 1).div_ceil(c);
    let half = 1usize << (c - 1);

    // Signed digits, least significant first. A digit above 2^(c-1) borrows
    // from the next position, which is why one extra position can appear.
    let digits: Vec<Vec<i32>> = mags
        .iter()
        .map(|m| {
            let mut out = Vec::with_capacity(nwin);
            let mut carry = 0i32;
            for w in 0..nwin {
                let mut v = 0i32;
                for b in 0..c {
                    let bit = w * c + b;
                    if bit < 192 && (m[bit / 64] >> (bit % 64)) & 1 == 1 {
                        v |= 1 << b;
                    }
                }
                v += carry;
                if v > half as i32 {
                    v -= 1 << c;
                    carry = 1;
                } else {
                    carry = 0;
                }
                out.push(v);
            }
            debug_assert_eq!(carry, 0);
            out
        })
        .collect();

    let mut buckets = vec![JacobianPoint::INFINITY; half];
    let mut result = JacobianPoint::INFINITY;
    for w in (0..nwin).rev() {
        for _ in 0..c {
            result = result.double();
        }
        buckets.fill(JacobianPoint::INFINITY);
        for (d, p) in digits.iter().zip(&pts) {
            let v = d[w];
            if v > 0 {
                buckets[v as usize - 1] = buckets[v as usize - 1].add_affine(p);
            } else if v < 0 {
                let i = (-v) as usize - 1;
                buckets[i] = buckets[i].add_affine(&p.negate());
            }
        }
        // sum(j * bucket[j-1]) by running sums from the top.
        let mut running = JacobianPoint::INFINITY;
        let mut sum = JacobianPoint::INFINITY;
        for b in buckets.iter().rev() {
            running = running.add(b);
            sum = sum.add(&running);
        }
        result = result.add(&sum);
    }
    result
}
