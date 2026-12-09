//go:build !(goexperiment.simd && arm64)

package secp384k1

// baseLookup sets r to entry d-1 of a fixed-base table row, reading every
// entry. For d = 0 it leaves r as the all-zero value, which is not a point.
func baseLookup(r *AffinePoint, row *[1<<baseWindow - 1]AffinePoint,
	d uint64) {

	var x, y [6]uint64
	for j := range row {
		mask := ctEq(uint64(j+1), d)
		for i := 0; i < 6; i++ {
			x[i] |= row[j].X.n[i] & mask
			y[i] |= row[j].Y.n[i] & mask
		}
	}
	r.X.n, r.Y.n = x, y
	r.Infinity = false
}
