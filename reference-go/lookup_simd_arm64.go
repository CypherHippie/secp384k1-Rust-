//go:build goexperiment.simd && arm64

package secp384k1

import "simd/archsimd"

// baseLookup sets r to entry d-1 of a fixed-base table row, reading every
// entry. For d = 0 it leaves r as the all-zero value, which is not a point.
//
// This is the NEON version, built with GOEXPERIMENT=simd. It masks and
// accumulates two limbs per instruction.
func baseLookup(r *AffinePoint, row *[1<<baseWindow - 1]AffinePoint,
	d uint64) {

	var x0, x1, x2, y0, y1, y2 archsimd.Uint64x2
	for j := range row {
		mask := archsimd.BroadcastUint64x2(ctEq(uint64(j+1), d))
		e := &row[j]

		x0 = x0.Or(archsimd.LoadUint64x2Array((*[2]uint64)(e.X.n[0:2])).And(mask))
		x1 = x1.Or(archsimd.LoadUint64x2Array((*[2]uint64)(e.X.n[2:4])).And(mask))
		x2 = x2.Or(archsimd.LoadUint64x2Array((*[2]uint64)(e.X.n[4:6])).And(mask))
		y0 = y0.Or(archsimd.LoadUint64x2Array((*[2]uint64)(e.Y.n[0:2])).And(mask))
		y1 = y1.Or(archsimd.LoadUint64x2Array((*[2]uint64)(e.Y.n[2:4])).And(mask))
		y2 = y2.Or(archsimd.LoadUint64x2Array((*[2]uint64)(e.Y.n[4:6])).And(mask))
	}

	x0.StoreArray((*[2]uint64)(r.X.n[0:2]))
	x1.StoreArray((*[2]uint64)(r.X.n[2:4]))
	x2.StoreArray((*[2]uint64)(r.X.n[4:6]))
	y0.StoreArray((*[2]uint64)(r.Y.n[0:2]))
	y1.StoreArray((*[2]uint64)(r.Y.n[2:4]))
	y2.StoreArray((*[2]uint64)(r.Y.n[4:6]))
	r.Infinity = false
}
