//! Points on `y^2 = x^3 + 7`, in affine and Jacobian coordinates.
//!
//! Everything here runs in variable time. The functions branch on whether
//! points are the identity or equal, and they must only see public data. The
//! secret-handling path is in [`crate::ct`].

use crate::field::FieldVal;

/// The constant in the curve equation `y^2 = x^3 + 7`.
pub(crate) const CURVE_B: u64 = 7;

/// A point in affine coordinates.
///
/// The point at infinity is marked by `infinity`, and its coordinates mean
/// nothing. There is no `Default`: a zero-filled point is not on the curve,
/// and the API makes it hard to build one.
#[derive(Clone, Copy, Debug)]
pub struct AffinePoint {
    pub(crate) x: FieldVal,
    pub(crate) y: FieldVal,
    pub(crate) infinity: bool,
}

/// A point `(X/Z^2, Y/Z^3)` in Jacobian coordinates.
#[derive(Clone, Copy, Debug)]
pub struct JacobianPoint {
    pub(crate) x: FieldVal,
    pub(crate) y: FieldVal,
    pub(crate) z: FieldVal,
    pub(crate) infinity: bool,
}

/// `Gx`, the x-coordinate of the generator.
pub(crate) const GENERATOR_X: FieldVal = FieldVal::from_u64(1);

/// `Gy`, where `G = (1, y)` and `y` is the smaller square root of 8.
pub(crate) const GENERATOR_Y: FieldVal = FieldVal::from_limbs(crate::consts::hex_limbs(concat!(
    "74ca6fba6612e219b7e2e1100ca93b9ca808c90a692df8",
    "1d671c842fceeaed9422614bee9aece32569bd9f8e6eef0065"
)));

/// Returns the generator `G = (1, y)`, where `y` is the smaller square root
/// of 8.
pub fn generator() -> AffinePoint {
    AffinePoint {
        x: GENERATOR_X,
        y: GENERATOR_Y,
        infinity: false,
    }
}

impl AffinePoint {
    /// The point at infinity.
    pub const INFINITY: AffinePoint = AffinePoint {
        x: FieldVal::ZERO,
        y: FieldVal::ZERO,
        infinity: true,
    };

    /// Builds a point from coordinates. It returns `None` when they are not
    /// on the curve.
    pub fn new(x: FieldVal, y: FieldVal) -> Option<AffinePoint> {
        let p = AffinePoint {
            x,
            y,
            infinity: false,
        };
        p.is_on_curve().then_some(p)
    }

    /// Returns the x-coordinate. It is meaningless for the point at infinity.
    pub fn x(&self) -> FieldVal {
        self.x
    }

    /// Returns the y-coordinate. It is meaningless for the point at infinity.
    pub fn y(&self) -> FieldVal {
        self.y
    }

    /// Reports whether this is the point at infinity.
    pub fn is_infinity(&self) -> bool {
        self.infinity
    }

    /// Reports whether the point satisfies `y^2 = x^3 + 7`. The point at
    /// infinity counts as on the curve.
    pub fn is_on_curve(&self) -> bool {
        if self.infinity {
            return true;
        }
        let lhs = self.y.square();
        let rhs = self.x.square() * &self.x + FieldVal::from_u64(CURVE_B);
        lhs == rhs
    }

    /// Returns `-self`.
    pub fn negate(&self) -> AffinePoint {
        AffinePoint {
            x: self.x,
            y: self.y.negate(),
            infinity: self.infinity,
        }
    }

    /// Returns the point with the given x-coordinate whose y-coordinate has
    /// the requested parity, or `None` when no such point exists. The result
    /// is normalized.
    pub fn lift_x(x: &FieldVal, odd: bool) -> Option<AffinePoint> {
        let rhs = x.square() * x + FieldVal::from_u64(CURVE_B);
        let mut y = rhs.sqrt()?;
        if y.is_odd() != odd {
            y = y.negate();
        }
        Some(AffinePoint {
            x: x.normalize(),
            y: y.normalize(),
            infinity: false,
        })
    }
}

impl PartialEq for AffinePoint {
    fn eq(&self, other: &AffinePoint) -> bool {
        if self.infinity || other.infinity {
            return self.infinity == other.infinity;
        }
        self.x == other.x && self.y == other.y
    }
}

impl Eq for AffinePoint {}

impl JacobianPoint {
    /// The point at infinity.
    pub const INFINITY: JacobianPoint = JacobianPoint {
        x: FieldVal::ZERO,
        y: FieldVal::ZERO,
        z: FieldVal::ZERO,
        infinity: true,
    };

    /// Returns the Jacobian form of `a`.
    pub fn from_affine(a: &AffinePoint) -> JacobianPoint {
        JacobianPoint {
            x: a.x,
            y: a.y,
            z: FieldVal::ONE,
            infinity: a.infinity,
        }
    }

    /// Reports whether this is the point at infinity.
    pub fn is_infinity(&self) -> bool {
        self.infinity || self.z.is_zero()
    }

    /// Converts to affine coordinates with one field inversion. The
    /// inversion is variable time, so the point must not depend on a secret.
    pub fn to_affine(&self) -> AffinePoint {
        if self.infinity {
            return AffinePoint::INFINITY;
        }
        let zi = self.z.inverse_var();
        let zi2 = zi.square();
        let zi3 = zi2 * zi;
        AffinePoint {
            x: (self.x * zi2).normalize(),
            y: (self.y * zi3).normalize(),
            infinity: false,
        }
    }

    /// Returns `2*self`. With curve coefficient `a = 0` the doubling costs
    /// three multiplications and four squarings.
    pub fn double(&self) -> JacobianPoint {
        // A point with y = 0 would have order two. The group order is an odd
        // prime, so no such point exists and only infinity needs a check.
        if self.infinity {
            return JacobianPoint::INFINITY;
        }

        let a = self.x.square();
        let b = self.y.square();
        let c = b.square();

        // D = 4*X*Y^2. The usual trick of trading this multiplication for a
        // squaring, D = 2*((X + B)^2 - A - C), costs three more additions,
        // and with saturated limbs an addition is a quarter of a
        // multiplication.
        let d = (self.x * b).mul_int(4);

        let e = a.mul_int(3);
        let f = e.square();

        // Z3 = 2*Y*Z.
        let z3 = (self.y * self.z).double();

        // X3 = F - 2D.
        let x3 = f - d.double();

        // Y3 = E*(D - X3) - 8C.
        let y3 = (d - x3) * e - c.mul_int(8);

        JacobianPoint {
            x: x3,
            y: y3,
            z: z3,
            infinity: false,
        }
    }

    /// Returns `self + b` for an affine `b`. The mixed addition costs eight
    /// multiplications and three squarings.
    pub fn add_affine(&self, b: &AffinePoint) -> JacobianPoint {
        self.add_affine_zr(b, None)
    }

    /// Like [`add_affine`](Self::add_affine), and also reports, when `zr` is
    /// given, the ratio `Z3/Z1` between the output and input z-coordinates.
    /// The ratio is only set on the generic path, where neither input is
    /// infinity and the points differ.
    pub(crate) fn add_affine_zr(
        &self,
        b: &AffinePoint,
        zr: Option<&mut FieldVal>,
    ) -> JacobianPoint {
        if b.infinity {
            return *self;
        }
        if self.infinity {
            return JacobianPoint::from_affine(b);
        }

        let z1z1 = self.z.square();
        let u2 = b.x * z1z1;
        let s2 = b.y * self.z * z1z1;
        let h = u2 - self.x;
        let mut r = s2 - self.y;

        if h.is_zero() {
            if r.is_zero() {
                return self.double();
            }
            return JacobianPoint::INFINITY;
        }

        let hh = h.square();
        let i = hh.mul_int(4);
        let j = h * i;
        r = r.double();
        let v = self.x * i;
        if let Some(zr) = zr {
            *zr = h.double();
        }

        // Z3 = 2*Z1*H, as a multiplication for the same reason as in
        // `double`.
        let z3 = (self.z * h).double();

        // X3 = r^2 - J - 2V.
        let x3 = r.square() - j - v.double();

        // Y3 = r*(V - X3) - 2*Y1*J.
        let y3 = (v - x3) * r - (self.y * j).double();

        JacobianPoint {
            x: x3,
            y: y3,
            z: z3,
            infinity: false,
        }
    }

    /// Returns `self + b`.
    #[allow(clippy::should_implement_trait)]
    pub fn add(&self, b: &JacobianPoint) -> JacobianPoint {
        if self.infinity {
            return *b;
        }
        if b.infinity {
            return *self;
        }

        let z1z1 = self.z.square();
        let z2z2 = b.z.square();
        let u1 = self.x * z2z2;
        let u2 = b.x * z1z1;
        let s1 = self.y * b.z * z2z2;
        let s2 = b.y * self.z * z1z1;
        let h = u2 - u1;
        let mut r = s2 - s1;

        if h.is_zero() {
            if r.is_zero() {
                return self.double();
            }
            return JacobianPoint::INFINITY;
        }

        let i = h.double().square();
        let j = h * i;
        r = r.double();
        let v = u1 * i;

        // Z3 = ((Z1 + Z2)^2 - Z1Z1 - Z2Z2)*H = 2*Z1*Z2*H.
        let z3 = ((self.z + b.z).square() - z1z1 - z2z2) * h;

        let x3 = r.square() - j - v.double();
        let y3 = (v - x3) * r - (s1 * j).double();

        JacobianPoint {
            x: x3,
            y: y3,
            z: z3,
            infinity: false,
        }
    }

    /// Returns `self + b` for an affine `b`, where `self` and the result are
    /// stored with their z-coordinates divided by `zscale`: the point they
    /// stand for is `(X, Y, Z*zscale)`. This is libsecp256k1's
    /// `gej_add_zinv_var`. It lets points from a table with `z = 1` join an
    /// accumulation that runs on the isomorphic curve of a table with a
    /// shared, nontrivial z, at the cost of one extra multiplication.
    pub(crate) fn add_affine_scaled(&self, b: &AffinePoint, zscale: &FieldVal) -> JacobianPoint {
        if b.infinity {
            return *self;
        }
        if self.infinity {
            // Store b as (x*s^2, y*s^3, 1), which stands for (x, y) once the
            // z-coordinate is scaled back by s.
            let s2 = zscale.square();
            return JacobianPoint {
                x: b.x * s2,
                y: b.y * s2 * zscale,
                z: FieldVal::ONE,
                infinity: false,
            };
        }

        let az = self.z * zscale;
        let z1z1 = az.square();
        let u2 = b.x * z1z1;
        let s2 = b.y * az * z1z1;
        let h = u2 - self.x;
        let mut r = s2 - self.y;

        if h.is_zero() {
            if r.is_zero() {
                return self.double();
            }
            return JacobianPoint::INFINITY;
        }

        let hh = h.square();
        let i = hh.mul_int(4);
        let j = h * i;
        r = r.double();
        let v = self.x * i;

        // The stored Z3 is 2*Z1*H with the stored Z1, not the scaled one.
        let z3 = (self.z * h).double();

        let x3 = r.square() - j - v.double();
        let y3 = (v - x3) * r - (self.y * j).double();

        JacobianPoint {
            x: x3,
            y: y3,
            z: z3,
            infinity: false,
        }
    }
}

/// Converts a slice of finite Jacobian points to affine with a single field
/// inversion, using Montgomery's trick.
pub(crate) fn batch_affine(input: &[JacobianPoint]) -> Vec<AffinePoint> {
    let mut out = vec![AffinePoint::INFINITY; input.len()];
    if input.is_empty() {
        return out;
    }

    // prefix[i] is the product of Z_0 ... Z_i.
    let mut prefix = Vec::with_capacity(input.len());
    prefix.push(input[0].z);
    for i in 1..input.len() {
        prefix.push(prefix[i - 1] * input[i].z);
    }

    let mut inv = prefix[input.len() - 1].inverse_var();
    for i in (0..input.len()).rev() {
        // zi is 1/Z_i, and inv becomes the inverse of the shorter prefix.
        let zi = if i == 0 {
            inv
        } else {
            let zi = inv * prefix[i - 1];
            inv = inv * input[i].z;
            zi
        };

        let zi2 = zi.square();
        out[i] = AffinePoint {
            x: (input[i].x * zi2).normalize(),
            y: (input[i].y * zi2 * zi).normalize(),
            infinity: false,
        };
    }
    out
}
