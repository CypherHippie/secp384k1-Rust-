//! Scalar multiplication: the endomorphism split, wNAF recoding, the
//! generator tables and the interleaved multi-scalar multiplication.
//!
//! All of it runs in variable time. It is for public data, which in the
//! signature scheme means verification and nothing else.

use std::sync::OnceLock;

use crate::arith::{add64, mul_add};
use crate::consts::hex_limbs;
use crate::field::FieldVal;
use crate::group::{batch_affine, generator, AffinePoint, JacobianPoint};
use crate::scalar::Scalar;

/// A primitive cube root of unity modulo `p`. The map `(x, y) -> (beta*x,
/// y)` equals multiplication by [`ENDO_LAMBDA`] on every curve point.
pub(crate) const ENDO_BETA: FieldVal = FieldVal::from_limbs(hex_limbs(concat!(
    "7096eccefa2057c85292100cf31e330d82ba2e5a7fa3ed",
    "0d44a178f27282f01b4b1ac1a17616e57647a1cf30efa78cfc"
)));

/// The primitive cube root of unity modulo `n` that matches [`ENDO_BETA`].
pub(crate) const ENDO_LAMBDA: Scalar = Scalar::from_limbs(hex_limbs(concat!(
    "1ed8c9e3ee45b84875020eea10bab47a8688231ff13",
    "6628392fcfbfe630b58519d3a4d5bd879c1d4c5c7f45bb95b0608"
)));

// The lattice {(u, v) : u + lambda*v = 0 mod n} has the reduced basis A =
// (Ax, Ay), B = (Bx, By) with determinant n. ENDO_NEG_AY is -Ay and ENDO_BY
// is By. Both are positive.
pub(crate) const ENDO_NEG_AY: Scalar = Scalar::from_limbs(hex_limbs(
    "706e83756048d046513ee92df4188392689ec0fea9efbffd",
));
pub(crate) const ENDO_BY: Scalar = Scalar::from_limbs(hex_limbs(
    "124f9d65e2c965c89a6edff7b53adb320992dca36a1ab5d45",
));

/// `round(2^576 * By / n)`. Multiplying a scalar by it and keeping the bits
/// above `2^576` approximates the division by `n` that the split needs, the
/// same way libsecp256k1 uses its `g1` with a 384-bit shift.
pub(crate) const ENDO_G1: [u64; 7] = hex_limbs(concat!(
    "124f9d65e2c965c89a6edff7b53adb320992dca36a1ab5d47",
    "1dea021d9bcb899e0209e3a8e9b2e219d7f02eccd22ad27f"
));

/// `round(2^576 * -Ay / n)`.
pub(crate) const ENDO_G2: [u64; 7] = hex_limbs(concat!(
    "706e83756048d046513ee92df4188392689ec0fea9efbffdc",
    "ff6ac6f097674c092697aa13adf9d13033b6603e77d3bd8"
));

/// Returns `round(k*g / 2^576)` as a scalar.
fn mul_shift_576(k: &Scalar, g: &[u64; 7]) -> Scalar {
    let mut t = [0u64; 13];
    for i in 0..6 {
        let mut c = 0;
        for j in 0..7 {
            (c, t[i + j]) = mul_add(k.n[i], g[j], t[i + j], c);
        }
        t[i + 7] = c;
    }

    // Bit 575 is the top bit of limb 8, and rounds the quotient.
    let mut r = Scalar::ZERO;
    let c;
    (r.n[0], c) = add64(t[9], t[8] >> 63, 0);
    let c2;
    (r.n[1], c2) = add64(t[10], 0, c);
    let c3;
    (r.n[2], c3) = add64(t[11], 0, c2);
    (r.n[3], _) = add64(t[12], 0, c3);
    r
}

/// Decomposes `k` as `k1 + k2*lambda mod n` and returns the magnitudes of
/// `k1` and `k2` together with their signs. Both magnitudes are below
/// `2^192`.
///
/// Each multiplier is within 1/2 of its exact value and `k` is below
/// `2^384`, so `k*g/2^576` is within `2^-193` of the exact quotient, and
/// after rounding `u` and `v` are within `1/2 + 2^-193` of `k*By/n` and
/// `-k*Ay/n`. That bounds each half by `(1/2 + 2^-193)*(|A_i| + |B_i|)`, and
/// `(|A_i| + |B_i|)/2` is at most `0.8*2^192` for this basis.
pub(crate) fn split_lambda(k: &Scalar) -> (Scalar, Scalar, bool, bool) {
    // (k1, k2) = (k, 0) - u*A - v*B with u = round(k*By/n) and v =
    // round(-k*Ay/n), so k2 = u*(-Ay) - v*By.
    let u = mul_shift_576(k, &ENDO_G1);
    let v = mul_shift_576(k, &ENDO_G2);

    let k2 = u * ENDO_NEG_AY - v * ENDO_BY;
    let mut k1 = k - k2 * ENDO_LAMBDA;
    let mut k2 = k2;

    let neg1 = k1.is_high();
    if neg1 {
        k1 = k1.negate();
    }
    let neg2 = k2.is_high();
    if neg2 {
        k2 = k2.negate();
    }
    (k1, k2, neg1, neg2)
}

/// Bounds the digit count of the recodings. Split scalars are below `2^192`
/// and full scalars below `2^384`, and the recoding may carry one bit past
/// the top.
pub(crate) const WNAF_LEN: usize = 386;

/// Writes the width-`w` non-adjacent form of `k` into `out` and returns the
/// number of digits used. Every nonzero digit is odd, lies strictly between
/// `-2^(w-1)` and `2^(w-1)`, and is followed by at least `w-1` zeros.
pub(crate) fn wnaf(out: &mut [i16; WNAF_LEN], k: &Scalar, w: u32) -> usize {
    *out = [0; WNAF_LEN];

    let get_bits = |pos: u32, count: u32| -> u64 {
        let (limb, off) = ((pos / 64) as usize, pos % 64);
        if limb >= 6 {
            return 0;
        }
        let mut v = k.n[limb] >> off;
        if off + count > 64 && limb + 1 < 6 {
            v |= k.n[limb + 1] << (64 - off);
        }
        v & ((1u64 << count) - 1)
    };

    let mut carry = 0u64;
    let mut last = 0usize;
    let mut bit = 0u32;
    while (bit as usize) < WNAF_LEN {
        if get_bits(bit, 1) == carry {
            bit += 1;
            continue;
        }

        let word = get_bits(bit, w) + carry;
        carry = (word >> (w - 1)) & 1;
        out[bit as usize] = (word as i64 - (carry << w) as i64) as i16;
        last = bit as usize + 1;
        bit += w;
    }
    last
}

/// The wNAF width for the variable point. Its table holds the 8 odd
/// multiples `P, 3P, ..., 15P`.
const WINDOW_P: u32 = 5;

/// The wNAF width for the generator. Its table is built once and holds the
/// 2048 odd multiples `G, 3G, ..., 4095G`.
const WINDOW_G: u32 = 13;

/// The digit width of the fixed-base table used by [`scalar_base_mult`],
/// which stores `d*16^i*G` for every digit `d` and position `i`.
pub(crate) const BASE_WINDOW: usize = 4;

/// The number of positions in the fixed-base table.
pub(crate) const BASE_ROWS: usize = 384 / BASE_WINDOW;

/// The number of nonzero digits per position.
pub(crate) const BASE_DIGITS: usize = (1 << BASE_WINDOW) - 1;

/// The number of odd multiples in a variable-point table.
const TABLE_SIZE_P: usize = 1 << (WINDOW_P - 2);

/// The precomputed tables for the generator.
pub(crate) struct Tables {
    /// The odd multiples of `G`.
    gen: Vec<AffinePoint>,
    /// The odd multiples of `lambda*G`, which share y-coordinates with
    /// `gen`.
    gen_lam: Vec<AffinePoint>,
    /// `base[i][d-1]` is `d*16^i*G`.
    pub(crate) base: Vec<[AffinePoint; BASE_DIGITS]>,
}

static TABLES: OnceLock<Tables> = OnceLock::new();

/// Returns the generator tables, building them on first use.
pub(crate) fn tables() -> &'static Tables {
    TABLES.get_or_init(init_tables)
}

/// Returns `P, 3P, ..., (2n-1)P` in Jacobian coordinates.
fn odd_multiples(p: &AffinePoint, n: usize) -> Vec<JacobianPoint> {
    let mut tbl = Vec::with_capacity(n);
    tbl.push(JacobianPoint::from_affine(p));
    let d = tbl[0].double();
    for i in 1..n {
        let next = tbl[i - 1].add(&d);
        tbl.push(next);
    }
    tbl
}

fn init_tables() -> Tables {
    let g = generator();
    let gen = batch_affine(&odd_multiples(&g, 1 << (WINDOW_G - 2)));
    let gen_lam = gen
        .iter()
        .map(|p| AffinePoint {
            x: (p.x * ENDO_BETA).normalize(),
            y: p.y,
            infinity: false,
        })
        .collect();

    let mut jac = Vec::with_capacity(BASE_ROWS * BASE_DIGITS);
    let mut base = JacobianPoint::from_affine(&g);
    for _ in 0..BASE_ROWS {
        let mut acc = base;
        for _ in 0..BASE_DIGITS {
            jac.push(acc);
            acc = acc.add(&base);
        }
        // After the loop acc is 16*base, the base of the next position.
        base = acc;
    }
    let aff = batch_affine(&jac);
    let base = aff
        .chunks_exact(BASE_DIGITS)
        .map(|row| <[AffinePoint; BASE_DIGITS]>::try_from(row).unwrap())
        .collect();

    Tables { gen, gen_lam, base }
}

/// Returns `k*G` using the fixed-base table: one mixed addition for each of
/// the 96 four-bit digits of `k`, with no doublings.
///
/// The table lookups index by secret digits and the addition is not
/// complete, so this function is not constant time. For secrets, the
/// signature scheme uses [`crate::ct`].
pub fn scalar_base_mult(k: &Scalar) -> JacobianPoint {
    let t = tables();
    let mut acc = JacobianPoint::INFINITY;
    for i in 0..BASE_ROWS {
        let d = (k.n[i / 16] >> ((i % 16) * 4) & 0xf) as usize;
        if d != 0 {
            acc = acc.add_affine(&t.base[i][d - 1]);
        }
    }
    acc
}

/// Fills `tbl` with `P, 3P, ..., 15P` without a field inversion and returns
/// the z-coordinate all entries share. This is the effective-affine
/// technique from libsecp256k1.
///
/// Let `d = 2P` with z-coordinate `dz`. The map `(x, y) -> (x*dz^2, y*dz^3)`
/// carries the curve to an isomorphic one `y^2 = x^3 + 7*dz^6` on which `d`
/// is affine. The `a = 0` formulas never read the constant term, so they work
/// there unchanged, and each step of the table becomes a cheap mixed addition
/// of `d`. The entries come out with different z-coordinates, each a known
/// multiple of the one before. Scaling every entry up to the last z gives a
/// table whose points all have the same z. That shared z is one more
/// isomorphism, so the entries can be used as affine points, and the single
/// correction is to multiply the final result's z-coordinate by the value
/// returned here.
fn odd_multiples_global_z(p: &AffinePoint, tbl: &mut [AffinePoint; TABLE_SIZE_P]) -> FieldVal {
    let d = JacobianPoint::from_affine(p).double();

    let dz2 = d.z.square();
    let dz3 = dz2 * d.z;
    let da = AffinePoint {
        x: d.x,
        y: d.y,
        infinity: false,
    };

    let mut jac = [JacobianPoint::INFINITY; TABLE_SIZE_P];
    let mut zr = [FieldVal::ZERO; TABLE_SIZE_P];
    jac[0] = JacobianPoint {
        x: p.x * dz2,
        y: p.y * dz3,
        z: FieldVal::ONE,
        infinity: false,
    };

    // (2i-1)P and 2P differ by a nonzero multiple of P below the group
    // order, so every addition takes the generic path and sets zr.
    for i in 1..TABLE_SIZE_P {
        jac[i] = jac[i - 1].add_affine_zr(&da, Some(&mut zr[i]));
    }

    // zs runs through z_last/z_i from the top of the table down.
    let last = TABLE_SIZE_P - 1;
    tbl[last] = AffinePoint {
        x: jac[last].x,
        y: jac[last].y,
        infinity: false,
    };
    let mut zs = zr[last];
    for i in (0..last).rev() {
        let zs2 = zs.square();
        tbl[i] = AffinePoint {
            x: jac[i].x * zs2,
            y: jac[i].y * zs2 * zs,
            infinity: false,
        };
        if i > 0 {
            zs = zs * zr[i];
        }
    }

    jac[last].z * d.z
}

/// One scalar-point pair of an interleaved multiplication.
struct Stream<'a> {
    naf: [i16; WNAF_LEN],
    len: usize,
    table: &'a [AffinePoint],
    neg: bool,

    /// Marks a table of true affine points that must be added through the
    /// shared z of the variable-point table.
    scaled: bool,
}

impl<'a> Stream<'a> {
    fn new(k: &Scalar, w: u32, table: &'a [AffinePoint], neg: bool, scaled: bool) -> Self {
        let mut naf = [0i16; WNAF_LEN];
        let len = wnaf(&mut naf, k, w);
        Stream {
            naf,
            len,
            table,
            neg,
            scaled,
        }
    }

    /// Accumulates the stream's contribution at one bit position.
    fn add(&self, acc: &JacobianPoint, bit: usize, global_z: &FieldVal) -> JacobianPoint {
        if bit >= self.len {
            return *acc;
        }
        let mut d = self.naf[bit];
        if d == 0 {
            return *acc;
        }

        let mut neg = self.neg;
        if d < 0 {
            d = -d;
            neg = !neg;
        }
        let mut pt = self.table[(d >> 1) as usize];
        if neg {
            pt.y = pt.y.negate();
        }
        if self.scaled {
            acc.add_affine_scaled(&pt, global_z)
        } else {
            acc.add_affine(&pt)
        }
    }
}

/// Returns `a*P + b*G` in variable time. This is the operation at the centre
/// of ECDSA and Schnorr verification. `P` must be on the curve: the table
/// construction relies on the group having prime order.
///
/// Each scalar is split with the endomorphism into two halves of about 192
/// bits, giving four streams: `P`, `lambda*P`, `G` and `lambda*G`. The
/// streams share one run of about 193 doublings, and each contributes a
/// table addition wherever its wNAF digit is nonzero. Either `a` or `b` may
/// be `None`.
pub fn double_scalar_mult(
    a: Option<&Scalar>,
    p: &AffinePoint,
    b: Option<&Scalar>,
) -> JacobianPoint {
    let mut tbl = [AffinePoint::INFINITY; TABLE_SIZE_P];
    let mut lam = [AffinePoint::INFINITY; TABLE_SIZE_P];
    let mut global_z = FieldVal::ONE;
    let mut streams: Vec<Stream<'_>> = Vec::with_capacity(4);

    let a = a.filter(|a| !a.is_zero() && !p.infinity);
    let have_p = a.is_some();

    if let Some(a) = a {
        let (k1, k2, neg1, neg2) = split_lambda(a);

        // The table for lambda*P reuses the y-coordinates of the table for
        // P and scales each x-coordinate by beta.
        global_z = odd_multiples_global_z(p, &mut tbl);
        for i in 0..TABLE_SIZE_P {
            lam[i] = AffinePoint {
                x: tbl[i].x * ENDO_BETA,
                y: tbl[i].y,
                infinity: false,
            };
        }

        streams.push(Stream::new(&k1, WINDOW_P, &tbl, neg1, false));
        streams.push(Stream::new(&k2, WINDOW_P, &lam, neg2, false));
    }

    if let Some(b) = b.filter(|b| !b.is_zero()) {
        let t = tables();
        let (k1, k2, neg1, neg2) = split_lambda(b);
        streams.push(Stream::new(&k1, WINDOW_G, &t.gen, neg1, have_p));
        streams.push(Stream::new(&k2, WINDOW_G, &t.gen_lam, neg2, have_p));
    }

    let top = streams.iter().map(|s| s.len).max().unwrap_or(0);

    let mut acc = JacobianPoint::INFINITY;
    for bit in (0..top).rev() {
        acc = acc.double();
        for s in &streams {
            acc = s.add(&acc, bit, &global_z);
        }
    }
    if have_p && !acc.infinity {
        acc.z = acc.z * global_z;
    }
    acc
}

/// Returns `k*P` in variable time, using the endomorphism split.
pub fn scalar_mult(k: &Scalar, p: &AffinePoint) -> JacobianPoint {
    double_scalar_mult(Some(k), p, None)
}

/// Returns `k*P` with a single width-5 wNAF over the full scalar and no
/// endomorphism. It exists to measure what the split buys.
#[doc(hidden)]
pub fn scalar_mult_plain(k: &Scalar, p: &AffinePoint) -> JacobianPoint {
    if p.infinity {
        return JacobianPoint::INFINITY;
    }

    let mut tbl = [AffinePoint::INFINITY; TABLE_SIZE_P];
    let global_z = odd_multiples_global_z(p, &mut tbl);

    let s = Stream::new(k, WINDOW_P, &tbl, false, false);
    let mut acc = JacobianPoint::INFINITY;
    for bit in (0..s.len).rev() {
        acc = acc.double();
        acc = s.add(&acc, bit, &FieldVal::ONE);
    }
    if !acc.infinity {
        acc.z = acc.z * global_z;
    }
    acc
}
