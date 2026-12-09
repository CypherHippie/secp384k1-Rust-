// Package curvesearch holds the arithmetic used to search for and verify
// 384-bit analogues of secp256k1: curves y^2 = x^3 + b over a prime field with
// p = 1 mod 3. It is research code built on math/big. Nothing here is constant
// time and none of it is meant for handling secrets.
package curvesearch

import (
	"errors"
	"math/big"
)

var (
	one   = big.NewInt(1)
	two   = big.NewInt(2)
	three = big.NewInt(3)
)

// Cornacchia3 returns positive x and y with x^2 + 3y^2 = p. Such a pair exists
// and is unique for every prime p = 1 mod 3.
func Cornacchia3(p *big.Int) (*big.Int, *big.Int, error) {
	r := new(big.Int).ModSqrt(new(big.Int).Sub(p, three), p)
	if r == nil {
		return nil, nil, errors.New("-3 is not a square modulo p")
	}

	// Run Euclid on (p, r) and stop at the first remainder below sqrt(p).
	a, b := new(big.Int).Set(p), r
	lim := new(big.Int).Sqrt(p)
	for b.Cmp(lim) > 0 {
		a, b = b, new(big.Int).Mod(a, b)
	}

	x := b
	rem := new(big.Int).Sub(p, new(big.Int).Mul(x, x))
	q, m := new(big.Int).DivMod(rem, three, new(big.Int))
	if m.Sign() != 0 {
		return nil, nil, errors.New("cornacchia: remainder not divisible by 3")
	}
	y := new(big.Int).Sqrt(q)
	if new(big.Int).Mul(y, y).Cmp(q) != 0 {
		return nil, nil, errors.New("cornacchia: remainder not a square")
	}

	return x, y, nil
}

// SixOrders returns the group orders of the six sextic twists y^2 = x^3 + b
// over F_p, for a prime p = 1 mod 3. With p = x^2 + 3y^2, the Frobenius traces
// are the traces of the six associates of x + y*sqrt(-3) in the Eisenstein
// integers: +-2x, +-(x+3y) and +-(x-3y). Every b != 0 gives one of these
// orders, and each order is attained by one sixth of the nonzero b.
func SixOrders(p *big.Int) ([]*big.Int, error) {
	x, y, err := Cornacchia3(p)
	if err != nil {
		return nil, err
	}

	y3 := new(big.Int).Mul(y, three)
	traces := []*big.Int{
		new(big.Int).Lsh(x, 1),
		new(big.Int).Add(x, y3),
		new(big.Int).Sub(x, y3),
	}

	p1 := new(big.Int).Add(p, one)
	orders := make([]*big.Int, 0, 6)
	for _, t := range traces {
		orders = append(orders, new(big.Int).Sub(p1, t))
		orders = append(orders, new(big.Int).Add(p1, t))
	}

	return orders, nil
}

// Curve is y^2 = x^3 + B over the prime field of size P.
type Curve struct {
	P, B *big.Int
}

// Point is a Jacobian point. Z = 0 encodes the point at infinity.
type Point struct {
	X, Y, Z *big.Int
}

// Infinity returns the identity element.
func Infinity() Point {
	return Point{big.NewInt(1), big.NewInt(1), big.NewInt(0)}
}

// IsInfinity reports whether the point is the identity.
func (pt Point) IsInfinity() bool {
	return pt.Z.Sign() == 0
}

func (c *Curve) mod(v *big.Int) *big.Int {
	return v.Mod(v, c.P)
}

// Lift returns the affine point with the given x-coordinate and the smaller of
// the two y-coordinates. It reports false when x^3 + B is not a square.
func (c *Curve) Lift(x *big.Int) (Point, bool) {
	rhs := new(big.Int).Exp(x, three, c.P)
	c.mod(rhs.Add(rhs, c.B))
	y := new(big.Int).ModSqrt(rhs, c.P)
	if y == nil {
		return Point{}, false
	}
	if alt := new(big.Int).Sub(c.P, y); alt.Cmp(y) < 0 {
		y = alt
	}

	return Point{new(big.Int).Set(x), y, big.NewInt(1)}, true
}

// Double returns 2*pt using the a = 0 doubling formulas.
func (c *Curve) Double(pt Point) Point {
	if pt.IsInfinity() || pt.Y.Sign() == 0 {
		return Infinity()
	}

	a := c.mod(new(big.Int).Mul(pt.X, pt.X))
	b := c.mod(new(big.Int).Mul(pt.Y, pt.Y))
	cc := c.mod(new(big.Int).Mul(b, b))

	d := new(big.Int).Add(pt.X, b)
	d.Mul(d, d).Sub(d, a).Sub(d, cc)
	c.mod(d.Lsh(d, 1))

	e := new(big.Int).Mul(a, three)
	f := c.mod(new(big.Int).Mul(e, e))

	x3 := new(big.Int).Sub(f, new(big.Int).Lsh(d, 1))
	c.mod(x3)

	y3 := new(big.Int).Sub(d, x3)
	y3.Mul(y3, e).Sub(y3, new(big.Int).Lsh(cc, 3))
	c.mod(y3)

	z3 := new(big.Int).Mul(pt.Y, pt.Z)
	c.mod(z3.Lsh(z3, 1))

	return Point{x3, y3, z3}
}

// Add returns p1 + p2.
func (c *Curve) Add(p1, p2 Point) Point {
	if p1.IsInfinity() {
		return p2
	}
	if p2.IsInfinity() {
		return p1
	}

	z1z1 := c.mod(new(big.Int).Mul(p1.Z, p1.Z))
	z2z2 := c.mod(new(big.Int).Mul(p2.Z, p2.Z))
	u1 := c.mod(new(big.Int).Mul(p1.X, z2z2))
	u2 := c.mod(new(big.Int).Mul(p2.X, z1z1))
	s1 := new(big.Int).Mul(p1.Y, p2.Z)
	c.mod(s1.Mul(s1, z2z2))
	s2 := new(big.Int).Mul(p2.Y, p1.Z)
	c.mod(s2.Mul(s2, z1z1))

	if u1.Cmp(u2) == 0 {
		if s1.Cmp(s2) == 0 {
			return c.Double(p1)
		}
		return Infinity()
	}

	h := c.mod(new(big.Int).Sub(u2, u1))
	r := c.mod(new(big.Int).Sub(s2, s1))
	hh := c.mod(new(big.Int).Mul(h, h))
	hhh := c.mod(new(big.Int).Mul(hh, h))
	v := c.mod(new(big.Int).Mul(u1, hh))

	x3 := new(big.Int).Mul(r, r)
	x3.Sub(x3, hhh).Sub(x3, new(big.Int).Lsh(v, 1))
	c.mod(x3)

	y3 := new(big.Int).Sub(v, x3)
	y3.Mul(y3, r).Sub(y3, new(big.Int).Mul(s1, hhh))
	c.mod(y3)

	z3 := new(big.Int).Mul(p1.Z, p2.Z)
	c.mod(z3.Mul(z3, h))

	return Point{x3, y3, z3}
}

// Mul returns k*pt for k >= 0 by double-and-add.
func (c *Curve) Mul(k *big.Int, pt Point) Point {
	acc := Infinity()
	for i := k.BitLen() - 1; i >= 0; i-- {
		acc = c.Double(acc)
		if k.Bit(i) == 1 {
			acc = c.Add(acc, pt)
		}
	}

	return acc
}

// Affine returns the affine coordinates of a finite point.
func (c *Curve) Affine(pt Point) (*big.Int, *big.Int) {
	zi := new(big.Int).ModInverse(pt.Z, c.P)
	zi2 := c.mod(new(big.Int).Mul(zi, zi))
	x := c.mod(new(big.Int).Mul(pt.X, zi2))
	y := new(big.Int).Mul(pt.Y, zi2)
	c.mod(y.Mul(y, zi))

	return x, y
}

// Generator returns the point with the smallest x >= 1 on the curve, taking
// the smaller y. For b = 7 and 8 a square this is G = (1, sqrt(8)).
func (c *Curve) Generator() Point {
	for x := int64(1); ; x++ {
		if pt, ok := c.Lift(big.NewInt(x)); ok {
			return pt
		}
	}
}

// Order identifies the group order of the curve among the six candidates from
// SixOrders, by multiplying points of small x until only one candidate kills
// all of them. The answer is exact: the group order is one of the six, and
// two distinct candidates differ by less than 6*sqrt(p), so both can kill a
// point only when its order is that small.
func (c *Curve) Order(orders []*big.Int) *big.Int {
	alive := orders
	for x := int64(1); len(alive) > 1 && x < 1000; x++ {
		pt, ok := c.Lift(big.NewInt(x))
		if !ok {
			continue
		}

		var next []*big.Int
		for _, n := range alive {
			if c.Mul(n, pt).IsInfinity() {
				next = append(next, n)
			}
		}
		alive = next
	}
	if len(alive) != 1 {
		return nil
	}

	return alive[0]
}

// SmoothPart splits v into h*r where h collects every prime factor below the
// bound, with multiplicity.
func SmoothPart(v *big.Int, bound uint64) (*big.Int, *big.Int) {
	h, r := big.NewInt(1), new(big.Int).Set(v)
	d, m, q := new(big.Int), new(big.Int), new(big.Int)
	for i := uint64(2); i < bound; i++ {
		if i > 2 && i%2 == 0 {
			continue
		}
		d.SetUint64(i)
		for {
			q.QuoRem(r, d, m)
			if m.Sign() != 0 {
				break
			}
			r.Set(q)
			h.Mul(h, d)
		}
	}

	return h, r
}

// EmbeddingDegreeAbove reports whether p^k != 1 mod n for every 1 <= k <=
// limit, so that the MOV and Frey-Ruck transfers land in a field of degree
// above the limit.
func EmbeddingDegreeAbove(p, n *big.Int, limit int) bool {
	base := new(big.Int).Mod(p, n)
	acc := big.NewInt(1)
	for k := 1; k <= limit; k++ {
		acc.Mul(acc, base).Mod(acc, n)
		if acc.Cmp(one) == 0 {
			return false
		}
	}

	return true
}

// IsPrimitiveRoot reports whether g has multiplicative order m - 1 modulo the
// prime m, given the distinct primes that divide m - 1. It checks that the
// list is complete, so a true result means the order is exactly m - 1. When g
// is a field prime and m a curve order, that order is the embedding degree.
func IsPrimitiveRoot(g, m *big.Int, primes []*big.Int) bool {
	mm1 := new(big.Int).Sub(m, one)
	base := new(big.Int).Mod(g, m)
	if new(big.Int).Exp(base, mm1, m).Cmp(one) != 0 {
		return false
	}

	rest := new(big.Int).Set(mm1)
	for _, q := range primes {
		if !q.ProbablyPrime(64) {
			return false
		}

		e := new(big.Int).Quo(mm1, q)
		if new(big.Int).Exp(base, e, m).Cmp(one) == 0 {
			return false
		}

		// Divide out every power of q. A prime that doesn't divide m - 1
		// at all makes the quotient above inexact and the list wrong.
		if new(big.Int).Mod(rest, q).Sign() != 0 {
			return false
		}
		for new(big.Int).Mod(rest, q).Sign() == 0 {
			rest.Quo(rest, q)
		}
	}

	return rest.Cmp(one) == 0
}

// CubeRoot returns the primitive cube root of unity (-1 + sqrt(-3))/2 modulo
// the prime m = 1 mod 3. The other primitive root is its square, m - 1 - root.
func CubeRoot(m *big.Int) *big.Int {
	s := new(big.Int).ModSqrt(new(big.Int).Sub(m, three), m)
	if s == nil {
		return nil
	}
	s.Sub(s, one)
	if s.Bit(0) == 1 {
		s.Add(s, m)
	}

	return s.Rsh(s, 1)
}

// GLV holds the endomorphism constants of a prime-order curve y^2 = x^3 + b.
// The map (x, y) -> (Beta*x, y) equals multiplication by Lambda. A and B are a
// basis of the lattice {(u, v) : u + Lambda*v = 0 mod n} with determinant n.
type GLV struct {
	Beta, Lambda *big.Int
	A, B         [2]*big.Int
}

// DeriveGLV computes the endomorphism constants for a generator g of prime
// order n. Lambda is the smaller of the two primitive cube roots of unity
// modulo n, and Beta is the root modulo p that matches it on g.
func (c *Curve) DeriveGLV(n *big.Int, g Point) (*GLV, error) {
	lam := CubeRoot(n)
	if alt := new(big.Int).Sub(n, lam); alt.Sub(alt, one).Cmp(lam) < 0 {
		lam = alt
	}

	lx, ly := c.Affine(c.Mul(lam, g))
	gx, gy := c.Affine(g)
	if ly.Cmp(gy) != 0 {
		return nil, errors.New("lambda*G does not share G's y-coordinate")
	}
	beta := new(big.Int).ModInverse(gx, c.P)
	c.mod(beta.Mul(beta, lx))
	if new(big.Int).Exp(beta, three, c.P).Cmp(one) != 0 || beta.Cmp(one) == 0 {
		return nil, errors.New("beta is not a primitive cube root of unity")
	}

	// Extended Euclid on (n, lambda). Each remainder r_i = s_i*n + t_i*lambda
	// gives the lattice vector (r_i, -t_i). The remainders around sqrt(n) are
	// the short ones.
	type row struct{ r, t *big.Int }
	rows := []row{
		{new(big.Int).Set(n), big.NewInt(0)},
		{new(big.Int).Set(lam), big.NewInt(1)},
	}
	lim := new(big.Int).Sqrt(n)
	stop := -1
	for {
		a, b := rows[len(rows)-2], rows[len(rows)-1]
		if b.r.Sign() == 0 {
			break
		}
		q := new(big.Int).Quo(a.r, b.r)
		r := new(big.Int).Sub(a.r, new(big.Int).Mul(q, b.r))
		t := new(big.Int).Sub(a.t, new(big.Int).Mul(q, b.t))
		rows = append(rows, row{r, t})
		if stop < 0 && r.Cmp(lim) < 0 {
			stop = len(rows) - 1
		}
		if stop >= 0 && len(rows)-1 == stop+1 {
			break
		}
	}

	vec := func(i int) [2]*big.Int {
		return [2]*big.Int{rows[i].r, new(big.Int).Neg(rows[i].t)}
	}
	norm := func(v [2]*big.Int) *big.Int {
		a := new(big.Int).Mul(v[0], v[0])
		return a.Add(a, new(big.Int).Mul(v[1], v[1]))
	}
	v1 := vec(stop)
	v2 := vec(stop - 1)
	if alt := vec(stop + 1); norm(alt).Cmp(norm(v2)) < 0 {
		v2 = alt
	}

	det := func(a, b [2]*big.Int) *big.Int {
		d := new(big.Int).Mul(a[0], b[1])
		return d.Sub(d, new(big.Int).Mul(a[1], b[0]))
	}
	switch d := det(v1, v2); {
	case d.Cmp(n) == 0:
	case new(big.Int).Neg(d).Cmp(n) == 0:
		v2 = [2]*big.Int{
			new(big.Int).Neg(v2[0]), new(big.Int).Neg(v2[1]),
		}
	default:
		return nil, errors.New("lattice basis determinant is not n")
	}

	return &GLV{Beta: beta, Lambda: lam, A: v1, B: v2}, nil
}

// Check verifies every identity the GLV split relies on, and returns the bit
// bound m such that both halves of every split scalar are below 2^m in
// magnitude under exact nearest-integer rounding.
func (g *GLV) Check(c *Curve, n *big.Int, gen Point) (int, error) {
	if new(big.Int).Exp(g.Beta, three, c.P).Cmp(one) != 0 ||
		g.Beta.Cmp(one) <= 0 {

		return 0, errors.New("beta is not a primitive cube root mod p")
	}
	if new(big.Int).Exp(g.Lambda, three, n).Cmp(one) != 0 ||
		g.Lambda.Cmp(one) <= 0 {

		return 0, errors.New("lambda is not a primitive cube root mod n")
	}

	lx, ly := c.Affine(c.Mul(g.Lambda, gen))
	gx, gy := c.Affine(gen)
	bx := c.mod(new(big.Int).Mul(g.Beta, gx))
	if lx.Cmp(bx) != 0 || ly.Cmp(gy) != 0 {
		return 0, errors.New("lambda*G != (beta*Gx, Gy)")
	}

	for _, v := range [][2]*big.Int{g.A, g.B} {
		s := new(big.Int).Mul(g.Lambda, v[1])
		if s.Add(s, v[0]).Mod(s, n).Sign() != 0 {
			return 0, errors.New("basis vector is outside the lattice")
		}
	}
	d := new(big.Int).Mul(g.A[0], g.B[1])
	d.Sub(d, new(big.Int).Mul(g.A[1], g.B[0]))
	if d.Cmp(n) != 0 {
		return 0, errors.New("basis determinant is not n")
	}

	// Each rounding error is at most 1/2, so |k_i| <= (|A_i| + |B_i|)/2.
	bits := 0
	for i := 0; i < 2; i++ {
		s := new(big.Int).Abs(g.A[i])
		s.Add(s, new(big.Int).Abs(g.B[i]))
		if b := s.BitLen() - 1; b > bits {
			bits = b
		}
	}

	return bits, nil
}
