---
title: Scalar arithmetic
type: implementation
updated: 2026-12-05
sources: [reference-go/scalar.go, lean/K384/Limbs/Scalar.lean, reference-go/secp384k1_test.go, docs/raw/2026-12-05-implementation-review.md]
---

> **Rust port.** This page was written against the Go implementation, now in
> `reference-go/`. The Rust crate runs the same algorithm, so the description
> holds. Function names are Go's (`mulAdd`, `scalarBaseMultCT`) and are
> `snake_case` in Rust. What changed is on the [Rust port page](rust-port.md).

# Scalar arithmetic

`scalar.go` implements the integers modulo the group order `n` as the type
`Scalar`: six 64-bit limbs, always fully reduced.

## Reduction

The one-word fold from [field arithmetic](field-arithmetic.md) doesn't apply
here, because `n` isn't close to a power of two in the same way. But it's
close enough to help. The complement

```text
D = 2³⁸⁴ − n
```

has 193 bits, and `2³⁸⁴ ≡ D (mod n)`. So a wide value folds by multiplying
its high part by `D` and adding it to the low part, which shrinks it by
almost three limbs per round. This is the scheme libsecp256k1 uses to reduce
a 512-bit product with its 129-bit complement.

`reduceWide` takes a 768-bit product down in four rounds:

| Round | Folds | Result is below |
|---|---|---|
| 1 | the top six limbs | 2³⁸⁴ + 2⁵⁷⁷ (ten limbs) |
| 2 | the top four limbs | 2³⁸⁴ + 2³⁸⁷ (seventh limb below 9) |
| 3 | the small seventh limb | may carry out once |
| 4 | that carry | below 2³⁸⁴ |

A final conditional subtraction of `n` (`reduceOnce`) finishes. It's
implemented as "add `D` and see whether it carries", which avoids a
comparison.

The fourth round exists because `D` has 193 bits, not 192 or fewer. With the
[smallest-c curve](../curves/smallest-c.md), whose `D` has 191 bits, three
rounds were enough.

## Other operations

`Inverse` and `InverseVar` are [safegcd](inversion.md), constant-time and
variable-time. Before that, inversion raised to `n − 2` with a fixed 4-bit
window and was more than ten times slower. That version is kept as
`inverseFermat` for the tests.

`IsHigh` compares against `(n − 1)/2`. The GLV split uses it to turn each
half into a magnitude and a sign
([GLV](../concepts/glv-endomorphism.md)).

## How it's tested

`TestScalarArithmetic` checks every operation against `math/big`.
`TestScalarReduceWide` feeds the reduction 768-bit inputs that a product of
two reduced scalars can't reach: 2,000 mixed patterns, plus all 4,096
combinations of all-zero and all-one limbs, which hit the largest carry each
round can see.

The [first review](../sources/implementation-review.md) checked the
three-round version for the earlier prime. The four-round version was written
afterwards. The [second review](../sources/second-review.md) ran 2 million
structured products through it against `math/big`, unreduced operands
included, without re-deriving its bounds, which are in the comments of
`reduceWide` and the table above.

Lean has since proven the reduction for every 768-bit input, along with
`Mul`, `Square`, `Add`, `Negate` and `Sub`, for a model extracted from this
file ([limb proofs](../verification/limb-proofs.md)). The proof re-derives
the carry bounds, and every carry the code drops is shown to be zero.
