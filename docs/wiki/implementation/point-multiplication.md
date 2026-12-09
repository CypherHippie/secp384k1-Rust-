---
title: Group operations and point multiplication
type: implementation
updated: 2026-12-06
sources: [reference-go/group.go, reference-go/ecmult.go, reference-go/secp384k1_test.go, docs/raw/2026-12-05-implementation-review.md]
---

> **Rust port.** This page was written against the Go implementation, now in
> `reference-go/`. The Rust crate runs the same algorithm, so the description
> holds. Function names are Go's (`mulAdd`, `scalarBaseMultCT`) and are
> `snake_case` in Rust. What changed is on the [Rust port page](rust-port.md).

# Group operations and point multiplication

`group.go` has the point types and addition formulas, and `ecmult.go` has
the three multiplication entry points.

## Coordinates and formulas

Points are Jacobian, `(X/Z², Y/Z³)`, with a flag for infinity. Because the
curve coefficient `a` is zero, doubling costs 3 multiplications and 4
squarings. Adding an affine point to a Jacobian one (mixed addition) costs
8 and 3, and a full Jacobian addition costs 11 and 5. None of the formulas
read the constant `b`, which the table trick below depends on.

The usual operation counts for these formulas are 2 and 5 for doubling and
7 and 4 for mixed addition. They get there by replacing a product such as
`4·X·Y²` with `2·((X + Y²)² − X² − Y⁴)`, a squaring and three additions. With
[saturated limbs](field-arithmetic.md) a squaring is barely cheaper than a
multiplication and an addition costs a third of one, so that trade loses,
and the code multiplies.

The formulas branch on infinity and on equal inputs. That's fine for
verification. The signing path uses different formulas
([constant-time signing](constant-time.md)).

## DoubleScalarMult: a·P + b·G

This is the operation at the centre of signature verification, and it's
where most of the techniques meet.

Both scalars are [split with the endomorphism](../concepts/glv-endomorphism.md)
into halves of at most 192 bits. That gives four scalar-point pairs: `P`,
`λP`, `G` and `λG`. Each half is recoded into width-w non-adjacent form
(wNAF), where at most one digit in every `w` is nonzero and nonzero digits
are odd. Then a single loop runs from the top bit down: double the
accumulator once, and for each of the four streams add a table entry if its
digit at this position is nonzero. This is Strauss's interleaving. The four
streams share about 193 doublings instead of paying for 384 each.

The tables hold odd multiples. For `P` the width is 5, so the table is
`P, 3P, ..., 15P`. The table for `λP` is the same table with each
x-coordinate multiplied by `β`, at one field multiplication per entry. For
`G` the width is 13, giving 2,048 odd multiples, built once on first use and
converted to affine with a single batched inversion, and `λG` gets its own
copy.

## The shared-z table

Mixed additions are cheaper than full ones, so the table for `P` should be
affine. Converting eight points to affine normally costs a field inversion,
about 9.5 µs, which is a seventh of the whole multiplication. libsecp256k1
avoids it, and so does this code (`oddMultiplesGlobalZ`).

Let `d = 2P`, with z-coordinate `dz`. The map `(x, y) → (x·dz², y·dz³)`
carries the curve to an isomorphic one on which `d` is affine. Since the
formulas ignore `b`, they work there unchanged, and each table step
`(2i+1)P = (2i−1)P + d` becomes a mixed addition. The entries come out with
different z-coordinates, each a known multiple of the one before (the
addition reports that ratio). Walking the table backwards and scaling every
entry up to the last z gives a table whose points share one z. A shared z is
just one more isomorphism, so the entries can be treated as affine, and the
only correction is to multiply the final result's z by that shared value.

The generator tables hold true affine points, which live on the original
curve, not the isomorphic one. `addAffineScaled` adds one of those to the
accumulator by folding the shared z into the formula, at the cost of one
extra multiplication. This is libsecp256k1's `gej_add_zinv_var`.

The construction assumes `P` is on the curve. Every table step is then a
generic addition, because `(2i−1)P` and `2P` can only coincide if `P` has
small order, and the group has prime order.

## ScalarMult and ScalarBaseMult

`ScalarMult(k, P)` is `DoubleScalarMult` with no generator term: two streams
instead of four.

`ScalarBaseMult(k)` uses a different table: every 4-bit digit at every one
of the 96 digit positions, 1,440 affine points in all. The multiplication is
at most 96 mixed additions and no doublings. It indexes the table directly
by digits of `k`, so it must not be used with secret scalars. For those
there is `scalarBaseMultCT`, which scans the same table with masks and uses
complete addition formulas ([constant-time signing](constant-time.md)).

Converting a result to affine takes one inversion, done with the
variable-time [safegcd](inversion.md).

## How it's tested

`TestScalarMult` checks all three entry points against the `math/big`
double-and-add in `curvesearch`, with edge-case scalars and with `P = G`.
`TestGroupLaw` covers the addition formulas, including adding a point to
itself, to its negation and to infinity, with aliased outputs.
`TestEndomorphism` checks `λ·G = (β·Gx, Gy)`.

The [first review](../sources/implementation-review.md) ran 8,856
further combinations against this code for the earlier prime, including
results at infinity and points such as `λG` and `−G`, and found no
discrepancy. The code in these two files didn't change in the move to the
new prime. Only the constants did.

Timings are on the [benchmarks](benchmarks.md) page.
