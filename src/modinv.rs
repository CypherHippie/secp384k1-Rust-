//! Modular inversion by Bernstein-Yang "safegcd" divsteps.
//!
//! This is a port of libsecp256k1's `modinv64` to 384-bit moduli, through the
//! Go reference. Divsteps run in batches of 62 so that each batch works on
//! single words and the full-width values are only touched once per batch.
//!
//! There are two drivers. [`mod_inv_var`] stops as soon as `g` reaches zero
//! and skips runs of zero bits, so its running time depends on the input.
//! [`mod_inv`] runs a fixed number of branch-free divsteps and is the one for
//! secrets.
//!
//! The Go code accumulates in a hand-rolled signed 128-bit type. Rust has
//! `i128`, which does the same job. Its multiplication of two `i64` values
//! is a single widening multiply, and none of its operations branch.

use crate::arith::barrier;
use crate::field::FIELD_P;
use crate::scalar::SCALAR_N;

/// Masks the low 62 bits of a word.
const M62: u64 = (1 << 62) - 1;

/// A signed integer in seven limbs of 62 bits, least significant first.
/// Limbs may be negative while a computation is in flight.
type Signed62 = [i64; 7];

/// A modulus in `Signed62` form and its inverse modulo `2^62`.
pub(crate) struct ModInfo {
    modulus: Signed62,
    inv62: u64,
}

/// The transition matrix of a batch of 62 divsteps, scaled by `2^62`.
struct Trans {
    u: i64,
    v: i64,
    q: i64,
    r: i64,
}

/// Converts six 64-bit limbs to `Signed62`.
const fn to_signed62(a: &[u64; 6]) -> Signed62 {
    [
        (a[0] & M62) as i64,
        ((a[0] >> 62 | a[1] << 2) & M62) as i64,
        ((a[1] >> 60 | a[2] << 4) & M62) as i64,
        ((a[2] >> 58 | a[3] << 6) & M62) as i64,
        ((a[3] >> 56 | a[4] << 8) & M62) as i64,
        ((a[4] >> 54 | a[5] << 10) & M62) as i64,
        (a[5] >> 52) as i64,
    ]
}

/// Converts a normalized `Signed62`, with every limb in `[0, 2^62)`, back to
/// six 64-bit limbs.
fn from_signed62(v: &Signed62) -> [u64; 6] {
    let v: [u64; 7] = core::array::from_fn(|i| v[i] as u64);
    [
        v[0] | v[1] << 62,
        v[1] >> 2 | v[2] << 60,
        v[2] >> 4 | v[3] << 58,
        v[3] >> 6 | v[4] << 56,
        v[4] >> 8 | v[5] << 54,
        v[5] >> 10 | v[6] << 52,
    ]
}

impl ModInfo {
    /// Builds the `ModInfo` for an odd modulus.
    const fn new(m: &[u64; 6]) -> ModInfo {
        // Newton iteration for the inverse of m modulo 2^64. Each step
        // doubles the number of correct low bits, starting from the three
        // that x = m has for any odd m.
        let mut x = m[0];
        let mut i = 0;
        while i < 6 {
            x = x.wrapping_mul(2u64.wrapping_sub(m[0].wrapping_mul(x)));
            i += 1;
        }
        ModInfo {
            modulus: to_signed62(m),
            inv62: x & M62,
        }
    }
}

pub(crate) const FIELD_MOD_INFO: ModInfo = ModInfo::new(&FIELD_P);
pub(crate) const SCALAR_MOD_INFO: ModInfo = ModInfo::new(&SCALAR_N);

/// Runs 62 divsteps on the low words of `f` and `g` and returns the new
/// `eta` and the transition matrix. `eta` is minus the delta of the paper.
/// The running time depends on the inputs.
fn divsteps62_var(mut eta: i64, f0: u64, g0: u64) -> (i64, Trans) {
    let (mut u, mut v, mut q, mut r) = (1u64, 0u64, 0u64, 1u64);
    let (mut f, mut g) = (f0, g0);
    let mut i = 62i64;

    loop {
        // Strip the trailing zeros of g, at most i of them.
        let zeros = (g | (!0u64 << i)).trailing_zeros() as i64;
        g >>= zeros;
        u <<= zeros;
        v <<= zeros;
        eta -= zeros;
        i -= zeros;
        if i == 0 {
            break;
        }

        // Both f and g are odd here. Pick a multiple w of f that clears as
        // many low bits of g as the remaining budget allows.
        let w: u64;
        if eta < 0 {
            eta = -eta;
            let nf = g;
            g = f.wrapping_neg();
            f = nf;
            let nu = q;
            q = u.wrapping_neg();
            u = nu;
            let nv = r;
            r = v.wrapping_neg();
            v = nv;

            let limit = i.min(eta + 1);
            let mask = (!0u64 >> (64 - limit)) & 63;

            // f*(f*f - 2) is the inverse of -f modulo 64.
            w = f
                .wrapping_mul(g)
                .wrapping_mul(f.wrapping_mul(f).wrapping_sub(2))
                & mask;
        } else {
            let limit = i.min(eta + 1);
            let mask = (!0u64 >> (64 - limit)) & 15;

            // w is the inverse of -f modulo 16.
            let mut ww = f.wrapping_add((f.wrapping_add(1) & 4) << 1);
            ww = ww.wrapping_neg().wrapping_mul(g) & mask;
            w = ww;
        }

        g = g.wrapping_add(f.wrapping_mul(w));
        q = q.wrapping_add(u.wrapping_mul(w));
        r = r.wrapping_add(v.wrapping_mul(w));
    }

    (
        eta,
        Trans {
            u: u as i64,
            v: v as i64,
            q: q as i64,
            r: r as i64,
        },
    )
}

/// Returns all ones when `x` is negative and zero otherwise. The barrier
/// keeps LLVM from turning the mask back into a branch on the sign, which
/// it does otherwise: `valgrind` showed a jump on the sign of `r[6]` in
/// [`normalize62`] before this was added.
#[inline(always)]
fn sign_mask(x: i64) -> i64 {
    barrier((x >> 63) as u64) as i64
}

/// Applies the transition matrix to `(d, e)` modulo the modulus: `(d, e)`
/// becomes `t*(d, e)/2^62`. Inputs and outputs lie in `(-2m, m)`.
fn update_de(d: &mut Signed62, e: &mut Signed62, t: &Trans, info: &ModInfo) {
    let (u, v, q, r) = (t.u, t.v, t.q, t.r);
    let sd = sign_mask(d[6]);
    let se = sign_mask(e[6]);

    // Start from the multiples of the modulus that bring negative inputs
    // back into range.
    let mut md = (u & sd) + (v & se);
    let mut me = (q & sd) + (r & se);

    let mut cd: i128 = u as i128 * d[0] as i128;
    cd += v as i128 * e[0] as i128;
    let mut ce: i128 = q as i128 * d[0] as i128;
    ce += r as i128 * e[0] as i128;

    // Adjust them so that the low 62 bits of both sums cancel.
    md -= (info.inv62.wrapping_mul(cd as u64).wrapping_add(md as u64) & M62) as i64;
    me -= (info.inv62.wrapping_mul(ce as u64).wrapping_add(me as u64) & M62) as i64;

    cd += info.modulus[0] as i128 * md as i128;
    ce += info.modulus[0] as i128 * me as i128;
    cd >>= 62;
    ce >>= 62;

    for i in 1..7 {
        cd += u as i128 * d[i] as i128;
        cd += v as i128 * e[i] as i128;
        cd += info.modulus[i] as i128 * md as i128;
        ce += q as i128 * d[i] as i128;
        ce += r as i128 * e[i] as i128;
        ce += info.modulus[i] as i128 * me as i128;

        d[i - 1] = (cd as u64 & M62) as i64;
        e[i - 1] = (ce as u64 & M62) as i64;
        cd >>= 62;
        ce >>= 62;
    }
    d[6] = cd as i64;
    e[6] = ce as i64;
}

/// Applies the transition matrix to the low `n` limbs of `(f, g)`: `(f, g)`
/// becomes `t*(f, g)/2^62`, which is exact.
fn update_fg(n: usize, f: &mut Signed62, g: &mut Signed62, t: &Trans) {
    let (u, v, q, r) = (t.u, t.v, t.q, t.r);

    let mut cf: i128 = u as i128 * f[0] as i128;
    cf += v as i128 * g[0] as i128;
    let mut cg: i128 = q as i128 * f[0] as i128;
    cg += r as i128 * g[0] as i128;
    cf >>= 62;
    cg >>= 62;

    for i in 1..n {
        cf += u as i128 * f[i] as i128;
        cf += v as i128 * g[i] as i128;
        cg += q as i128 * f[i] as i128;
        cg += r as i128 * g[i] as i128;

        f[i - 1] = (cf as u64 & M62) as i64;
        g[i - 1] = (cg as u64 & M62) as i64;
        cf >>= 62;
        cg >>= 62;
    }
    f[n - 1] = cf as i64;
    g[n - 1] = cg as i64;
}

/// Brings `r` from `(-2m, m)` into `[0, m)`, negating it first when `sign`
/// is negative.
fn normalize62(r: &mut Signed62, sign: i64, info: &ModInfo) {
    let cond_add = sign_mask(r[6]);
    for i in 0..7 {
        r[i] += info.modulus[i] & cond_add;
    }

    let cond_neg = sign_mask(sign);
    for x in r.iter_mut() {
        *x = (*x ^ cond_neg) - cond_neg;
    }
    for i in 0..6 {
        r[i + 1] += r[i] >> 62;
        r[i] &= M62 as i64;
    }

    let cond_add = sign_mask(r[6]);
    for i in 0..7 {
        r[i] += info.modulus[i] & cond_add;
    }
    for i in 0..6 {
        r[i + 1] += r[i] >> 62;
        r[i] &= M62 as i64;
    }
}

/// The number of 62-divstep batches the constant-time inverse runs.
///
/// Theorem 11.2 of Bernstein and Yang, "Fast constant-time gcd computation
/// and modular inversion", bounds the divsteps needed for inputs of at most
/// `d >= 46` bits by `floor((49d + 57)/17)`. For `d = 384` that is 1110, and
/// 18 batches give 1116.
///
/// libsecp256k1 now uses a variant that starts delta at 1/2 and needs fewer
/// steps, but its bound was established by a computation specific to 256
/// bits. The original variant is used here because its bound is a theorem
/// for every size.
const CT_BATCHES: usize = 18;

/// Runs 62 divsteps on the low words of `f` and `g` without branching and
/// returns the new `eta` and the transition matrix. `eta` is minus the delta
/// of the paper.
fn divsteps62(mut eta: i64, f0: u64, g0: u64) -> (i64, Trans) {
    let (mut u, mut v, mut q, mut r) = (1u64, 0u64, 0u64, 1u64);
    let (mut f, mut g) = (f0, g0);

    for _ in 0..62 {
        // c1 is set when eta < 0, that is delta > 0, and c2 when g is odd.
        let mut c1 = sign_mask(eta) as u64;
        let c2 = barrier((g & 1).wrapping_neg());

        // x, y, z are f, u, v, negated when delta > 0.
        let x = (f ^ c1).wrapping_sub(c1);
        let y = (u ^ c1).wrapping_sub(c1);
        let z = (v ^ c1).wrapping_sub(c1);

        // Add them into g, q, r when g is odd, making g even.
        g = g.wrapping_add(x & c2);
        q = q.wrapping_add(y & c2);
        r = r.wrapping_add(z & c2);

        // When delta > 0 and g was odd, negate eta and move the old g, q, r
        // into f, u, v. Either way eta drops by one.
        c1 &= c2;
        eta = ((eta as u64 ^ c1).wrapping_sub(c1.wrapping_add(1))) as i64;
        f = f.wrapping_add(g & c1);
        u = u.wrapping_add(q & c1);
        v = v.wrapping_add(r & c1);

        g >>= 1;
        u <<= 1;
        v <<= 1;
    }

    (
        eta,
        Trans {
            u: u as i64,
            v: v as i64,
            q: q as i64,
            r: r as i64,
        },
    )
}

/// Sets `x` to its inverse modulo the modulus of `info`. Its sequence of
/// operations does not depend on `x`. `x` must be below the modulus. The
/// inverse of zero is zero.
pub(crate) fn mod_inv(x: &mut [u64; 6], info: &ModInfo) {
    let mut d: Signed62 = [0; 7];
    let mut e: Signed62 = [1, 0, 0, 0, 0, 0, 0];
    let mut f = info.modulus;
    let mut g = to_signed62(x);
    let mut eta = -1i64;

    for _ in 0..CT_BATCHES {
        let t;
        (eta, t) = divsteps62(eta, f[0] as u64, g[0] as u64);
        update_de(&mut d, &mut e, &t, info);
        update_fg(7, &mut f, &mut g, &t);
    }

    // g is now zero and f is plus or minus the gcd, which is one for a
    // nonzero x. d is the inverse up to that sign.
    normalize62(&mut d, f[6], info);
    *x = from_signed62(&d);
}

/// Sets `x` to its inverse modulo the modulus of `info`, in variable time.
/// `x` must be below the modulus. The inverse of zero is zero.
pub(crate) fn mod_inv_var(x: &mut [u64; 6], info: &ModInfo) {
    let mut d: Signed62 = [0; 7];
    let mut e: Signed62 = [1, 0, 0, 0, 0, 0, 0];
    let mut f = info.modulus;
    let mut g = to_signed62(x);
    let mut n = 7usize;
    let mut eta = -1i64;

    loop {
        let t;
        (eta, t) = divsteps62_var(eta, f[0] as u64, g[0] as u64);
        update_de(&mut d, &mut e, &t, info);
        update_fg(n, &mut f, &mut g, &t);

        // Done once g is zero.
        if g[0] == 0 {
            let mut rest = 0i64;
            for gj in g.iter().take(n).skip(1) {
                rest |= gj;
            }
            if rest == 0 {
                break;
            }
        }

        // Drop the top limb once it is only sign extension in both f and g.
        let (fn_, gn) = (f[n - 1], g[n - 1]);
        let mut cond = (n as i64 - 2) >> 63;
        cond |= fn_ ^ (fn_ >> 63);
        cond |= gn ^ (gn >> 63);
        if cond == 0 {
            f[n - 2] |= ((fn_ as u64) << 62) as i64;
            g[n - 2] |= ((gn as u64) << 62) as i64;
            n -= 1;
        }
    }

    // f is now plus or minus one, and d is the inverse up to that sign.
    normalize62(&mut d, f[n - 1], info);
    *x = from_signed62(&d);
}
