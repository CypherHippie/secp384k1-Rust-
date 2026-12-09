package secp384k1

// curveB is the constant in the curve equation y^2 = x^3 + 7.
const curveB = 7

// AffinePoint is a point in affine coordinates. The zero value is not a valid
// point. The point at infinity is marked by Infinity.
type AffinePoint struct {
	X, Y     FieldVal
	Infinity bool
}

// JacobianPoint is a point (X/Z^2, Y/Z^3) in Jacobian coordinates.
type JacobianPoint struct {
	X, Y, Z  FieldVal
	Infinity bool
}

// Generator returns G = (1, y), where y is the smaller square root of 8.
func Generator() AffinePoint {
	return AffinePoint{X: generatorX, Y: generatorY}
}

// IsOnCurve reports whether the point satisfies y^2 = x^3 + 7.
func (p *AffinePoint) IsOnCurve() bool {
	if p.Infinity {
		return true
	}

	var lhs, rhs, b FieldVal
	lhs.Square(&p.Y)
	rhs.Square(&p.X).Mul(&rhs, &p.X)
	rhs.Add(&rhs, b.SetInt(curveB))

	return lhs.Equal(&rhs)
}

// Negate sets p = -a and returns p.
func (p *AffinePoint) Negate(a *AffinePoint) *AffinePoint {
	p.X = a.X
	p.Y.Negate(&a.Y)
	p.Infinity = a.Infinity

	return p
}

// Equal reports whether two affine points are the same.
func (p *AffinePoint) Equal(a *AffinePoint) bool {
	if p.Infinity || a.Infinity {
		return p.Infinity == a.Infinity
	}

	return p.X.Equal(&a.X) && p.Y.Equal(&a.Y)
}

// LiftX sets p to the point with the given x-coordinate whose y-coordinate has
// the requested parity. It reports false when no such point exists.
func (p *AffinePoint) LiftX(x *FieldVal, odd bool) bool {
	var rhs, b FieldVal
	rhs.Square(x).Mul(&rhs, x)
	rhs.Add(&rhs, b.SetInt(curveB))

	var y FieldVal
	if _, ok := y.Sqrt(&rhs); !ok {
		return false
	}
	if y.IsOdd() != odd {
		y.Negate(&y)
	}
	p.X, p.Y, p.Infinity = *x, y, false
	p.X.Normalize()
	p.Y.Normalize()

	return true
}

// SetAffine sets p to the Jacobian form of a and returns p.
func (p *JacobianPoint) SetAffine(a *AffinePoint) *JacobianPoint {
	p.X, p.Y, p.Infinity = a.X, a.Y, a.Infinity
	p.Z.SetInt(1)

	return p
}

// Affine converts p to affine coordinates with one field inversion. The
// inversion is variable time, so p must not depend on a secret.
func (p *JacobianPoint) Affine() AffinePoint {
	if p.Infinity {
		return AffinePoint{Infinity: true}
	}

	var zi, zi2, zi3 FieldVal
	zi.InverseVar(&p.Z)
	zi2.Square(&zi)
	zi3.Mul(&zi2, &zi)

	var r AffinePoint
	r.X.Mul(&p.X, &zi2).Normalize()
	r.Y.Mul(&p.Y, &zi3).Normalize()

	return r
}

// Double sets p = 2a and returns p. With curve coefficient a = 0 the doubling
// costs three multiplications and four squarings.
func (p *JacobianPoint) Double(a *JacobianPoint) *JacobianPoint {
	// A point with y = 0 would have order two. The group order is an odd
	// prime, so no such point exists and only infinity needs a check.
	if a.Infinity {
		p.Infinity = true
		return p
	}

	var A, B, C, D, E, F, t FieldVal
	A.Square(&a.X)
	B.Square(&a.Y)
	C.Square(&B)

	// D = 4*X*Y^2. The usual trick of trading this multiplication for a
	// squaring, D = 2*((X + B)^2 - A - C), costs three more additions, and
	// with saturated limbs an addition is a quarter of a multiplication.
	D.Mul(&a.X, &B)
	D.MulInt(&D, 4)

	E.MulInt(&A, 3)
	F.Square(&E)

	// Z3 = 2*Y*Z, computed first because p may alias a.
	p.Z.Mul(&a.Y, &a.Z)
	p.Z.Double(&p.Z)

	// X3 = F - 2D.
	p.X.Sub(&F, t.Double(&D))

	// Y3 = E*(D - X3) - 8C.
	t.Sub(&D, &p.X).Mul(&t, &E)
	p.Y.Sub(&t, C.MulInt(&C, 8))
	p.Infinity = false

	return p
}

// AddAffine sets p = a + b for an affine b and returns p. The mixed addition
// costs eight multiplications and three squarings. It runs in variable time.
func (p *JacobianPoint) AddAffine(a *JacobianPoint,
	b *AffinePoint) *JacobianPoint {

	return p.addAffineZR(a, b, nil)
}

// addAffineZR is AddAffine that also reports, when zr is not nil, the ratio
// Z3/Z1 between the output and input z-coordinates. The ratio is only set on
// the generic path, where neither input is infinity and the points differ.
func (p *JacobianPoint) addAffineZR(a *JacobianPoint, b *AffinePoint,
	zr *FieldVal) *JacobianPoint {

	if b.Infinity {
		*p = *a
		return p
	}
	if a.Infinity {
		return p.SetAffine(b)
	}

	var z1z1, u2, s2, h, hh, i, j, r, v, t FieldVal
	z1z1.Square(&a.Z)
	u2.Mul(&b.X, &z1z1)
	s2.Mul(&b.Y, &a.Z).Mul(&s2, &z1z1)
	h.Sub(&u2, &a.X)
	r.Sub(&s2, &a.Y)

	if h.IsZero() {
		if r.IsZero() {
			return p.Double(a)
		}
		p.Infinity = true

		return p
	}

	hh.Square(&h)
	i.MulInt(&hh, 4)
	j.Mul(&h, &i)
	r.Double(&r)
	v.Mul(&a.X, &i)
	if zr != nil {
		zr.Double(&h)
	}

	// Z3 = 2*Z1*H, as a multiplication for the same reason as in Double.
	var z3 FieldVal
	z3.Mul(&a.Z, &h)
	z3.Double(&z3)

	// X3 = r^2 - J - 2V.
	var x3 FieldVal
	x3.Square(&r).Sub(&x3, &j).Sub(&x3, t.Double(&v))

	// Y3 = r*(V - X3) - 2*Y1*J.
	var y3 FieldVal
	y3.Sub(&v, &x3).Mul(&y3, &r)
	t.Mul(&a.Y, &j)
	y3.Sub(&y3, t.Double(&t))

	p.X, p.Y, p.Z, p.Infinity = x3, y3, z3, false

	return p
}

// Add sets p = a + b and returns p. It runs in variable time.
func (p *JacobianPoint) Add(a, b *JacobianPoint) *JacobianPoint {
	if a.Infinity {
		*p = *b
		return p
	}
	if b.Infinity {
		*p = *a
		return p
	}

	var z1z1, z2z2, u1, u2, s1, s2, h, i, j, r, v, t FieldVal
	z1z1.Square(&a.Z)
	z2z2.Square(&b.Z)
	u1.Mul(&a.X, &z2z2)
	u2.Mul(&b.X, &z1z1)
	s1.Mul(&a.Y, &b.Z).Mul(&s1, &z2z2)
	s2.Mul(&b.Y, &a.Z).Mul(&s2, &z1z1)
	h.Sub(&u2, &u1)
	r.Sub(&s2, &s1)

	if h.IsZero() {
		if r.IsZero() {
			return p.Double(a)
		}
		p.Infinity = true

		return p
	}

	i.Double(&h)
	i.Square(&i)
	j.Mul(&h, &i)
	r.Double(&r)
	v.Mul(&u1, &i)

	// Z3 = ((Z1 + Z2)^2 - Z1Z1 - Z2Z2)*H = 2*Z1*Z2*H.
	var z3 FieldVal
	z3.Add(&a.Z, &b.Z)
	z3.Square(&z3).Sub(&z3, &z1z1).Sub(&z3, &z2z2).Mul(&z3, &h)

	var x3 FieldVal
	x3.Square(&r).Sub(&x3, &j).Sub(&x3, t.Double(&v))

	var y3 FieldVal
	y3.Sub(&v, &x3).Mul(&y3, &r)
	t.Mul(&s1, &j)
	y3.Sub(&y3, t.Double(&t))

	p.X, p.Y, p.Z, p.Infinity = x3, y3, z3, false

	return p
}

// addAffineScaled sets p = a + b for an affine b, where a and p are stored
// with their z-coordinates divided by zscale: the point they stand for is
// (X, Y, Z*zscale). This is libsecp256k1's gej_add_zinv_var. It lets points
// from a table with z = 1 join an accumulation that runs on the isomorphic
// curve of a table with a shared, nontrivial z, at the cost of one extra
// multiplication.
func (p *JacobianPoint) addAffineScaled(a *JacobianPoint, b *AffinePoint,
	zscale *FieldVal) *JacobianPoint {

	if b.Infinity {
		*p = *a
		return p
	}
	if a.Infinity {
		// Store b as (x*s^2, y*s^3, 1), which stands for (x, y) once the
		// z-coordinate is scaled back by s.
		var s2 FieldVal
		s2.Square(zscale)
		p.X.Mul(&b.X, &s2)
		p.Y.Mul(&b.Y, &s2).Mul(&p.Y, zscale)
		p.Z.SetInt(1)
		p.Infinity = false

		return p
	}

	var az, z1z1, u2, s2, h, hh, i, j, r, v, t FieldVal
	az.Mul(&a.Z, zscale)
	z1z1.Square(&az)
	u2.Mul(&b.X, &z1z1)
	s2.Mul(&b.Y, &az).Mul(&s2, &z1z1)
	h.Sub(&u2, &a.X)
	r.Sub(&s2, &a.Y)

	if h.IsZero() {
		if r.IsZero() {
			return p.Double(a)
		}
		p.Infinity = true

		return p
	}

	hh.Square(&h)
	i.MulInt(&hh, 4)
	j.Mul(&h, &i)
	r.Double(&r)
	v.Mul(&a.X, &i)

	// The stored Z3 is 2*Z1*H with the stored Z1, not the scaled one.
	var z3 FieldVal
	z3.Mul(&a.Z, &h)
	z3.Double(&z3)

	var x3 FieldVal
	x3.Square(&r).Sub(&x3, &j).Sub(&x3, t.Double(&v))

	var y3 FieldVal
	y3.Sub(&v, &x3).Mul(&y3, &r)
	t.Mul(&a.Y, &j)
	y3.Sub(&y3, t.Double(&t))

	p.X, p.Y, p.Z, p.Infinity = x3, y3, z3, false

	return p
}

// batchAffine converts a slice of finite Jacobian points to affine with a
// single field inversion, using Montgomery's trick.
func batchAffine(in []JacobianPoint) []AffinePoint {
	out := make([]AffinePoint, len(in))
	if len(in) == 0 {
		return out
	}

	// prefix[i] is the product of Z_0 ... Z_i.
	prefix := make([]FieldVal, len(in))
	prefix[0] = in[0].Z
	for i := 1; i < len(in); i++ {
		prefix[i].Mul(&prefix[i-1], &in[i].Z)
	}

	var inv FieldVal
	inv.InverseVar(&prefix[len(in)-1])
	for i := len(in) - 1; i >= 0; i-- {
		// zi is 1/Z_i, and inv becomes the inverse of the shorter prefix.
		var zi, zi2 FieldVal
		if i == 0 {
			zi = inv
		} else {
			zi.Mul(&inv, &prefix[i-1])
			inv.Mul(&inv, &in[i].Z)
		}

		zi2.Square(&zi)
		out[i].X.Mul(&in[i].X, &zi2).Normalize()
		out[i].Y.Mul(&in[i].Y, &zi2).Mul(&out[i].Y, &zi).Normalize()
	}

	return out
}
