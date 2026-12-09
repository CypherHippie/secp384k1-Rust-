---
title: Field arithmetic
type: implementation
updated: 2026-12-05
sources: [reference-go/field.go, lean/K384/Limbs/Field.lean, reference-go/secp384k1_test.go, docs/raw/2026-12-05-implementation-review.md, docs/raw/2026-12-06-second-review.md]
---

> **Rust port.** This page was written against the Go implementation, now in
> `reference-go/`. The Rust crate runs the same algorithm, so the description
> holds. Function names are Go's (`mulAdd`, `scalarBaseMultCT`) and are
> `snake_case` in Rust. What changed is on the [Rust port page](rust-port.md).

# Field arithmetic

`field.go` implements the integers modulo `p = 2³⁸⁴ − 225,114,369` as the
type `FieldVal`.

## Six saturated limbs

A `FieldVal` is six 64-bit limbs, little-endian, using all 64 bits of each.

libsecp256k1 made the opposite choice. Its 64-bit field uses five 52-bit
limbs, leaving 12 spare bits per limb, because portable C has no way to read
the carry flag and the spare bits let additions skip carry propagation
altogether. Go doesn't have that problem. `bits.Add64` and `bits.Mul64` give
add-with-carry and the full 128-bit product, and the compiler turns each into
a single instruction. With carries cheap, saturated limbs win on
multiplication: 36 word products for 6×64 against 49 for the 7×56 layout that
384 bits would need.

The trade is that additions do propagate carries. An addition costs about a
third of a multiplication ([benchmarks](benchmarks.md)), which is enough to
shape the point formulas: where a textbook formula trades a multiplication
for a squaring and three additions, this code keeps the multiplication
([point multiplication](point-multiplication.md)). Nobody has measured a
lazy-limb variant in Go. It's on the
[open questions](../open-questions.md) list.

## Two carry chains per row

The product `mul6` goes row by row: `a[i]` times all six limbs of `b`, added
into the running sum. The textbook inner step is a multiply-accumulate,
`hi:lo = a·b + t + c`, which needs two separate carries per product, and Go
compiles each into a conditional set and an extra add.

The code instead takes the six low words and six high words of a row's
products and adds them as two plain add-with-carry chains, one for the lows
and one for the highs shifted up a limb. A chain of `bits.Add64` calls
compiles to consecutive ADCS instructions. On arm64 this took the raw
768-bit product from about 14.5 ns to about 7.7 ns, and a whole field
multiplication from about 27 ns to about 17 ns. `reduce` and `sqr6` use the
same shape.

The top word of each row is `h5 + c + d` for the two chain carries `c` and
`d`. It can't overflow, because a 384-bit running sum plus a 64×384-bit
product fits in seven words.

## Reduction

Since `2³⁸⁴ ≡ 225114369 (mod p)`, a 768-bit product `lo + 2³⁸⁴·hi` reduces to
`lo + 225114369·hi`. That's six single-word multiplies and two carry
chains (`reduce`). The constant has 28 bits, so the carry out of that fold is below
2²⁹, and folding it once more is a single multiply into the low limb
(`foldCarry`). A last carry out of that second fold can only happen when the
value has wrapped to something tiny, so adding the constant one more time
can't overflow. That holds when `(c + 1)·225114369 ≤ 2⁶⁴` for an overflow
`c`, which is the bound the Lean proof of `foldCarry` uses
([limb proofs](../verification/limb-proofs.md)).

## Weak reduction

Operations return any representative below 2³⁸⁴, which may exceed `p` by
less than the fold constant. Every operation accepts such inputs.
`Normalize` produces the canonical value, and only comparison
(`Equal`, `IsZero`, `IsOdd`) and serialization (`Bytes`) call it. This is
the same idea as libsecp256k1's magnitude tracking, reduced to its simplest
case: there's one magnitude, and it never grows.

## Squaring

`sqr6` computes the 15 cross products once, doubles them, and adds the 6
diagonal squares, for 21 word products instead of 36. The doubling is done
with shifts, which keeps the eleven words independent of each other. Doing
it by adding the cross terms to themselves would put one carry through all
of them, and measured slower.

`fieldSqr` is `sqr6` and `reduce` written as one function, so that the
twelve product words stay in registers between the two steps instead of
going through memory. The same fusion for multiplication measured slower:
a full product needs more live words than arm64 has registers, and the
spills cost more than the fusion saved. So `Mul` calls `mul6` then `reduce`.

## Square roots

A square root is a fixed exponentiation, since `p ≡ 3 (mod 4)`:

```text
(p + 1)/4 = (2³⁵⁶ − 1)·2²⁶ + 0xa541c0
```

`pow2_356m1` computes `a^(2³⁵⁶ − 1)` with an addition chain that builds runs
of 1, 2, 3, 6, 12, 24, 48, 96 and 192 ones and joins
192 + 96 + 48 + 12 + 6 + 2. A square-and-multiply over the low bits finishes
the exponent. `Sqrt` squares its result to check that the input was a
square.

## Inversion

Inversion used to be the same kind of exponentiation, by `p − 2`. It is now
safegcd, in a constant-time and a variable-time form. See
[modular inversion](inversion.md). The Fermat version is still in the code
as `inverseFermat`, as a cross-check for the tests.

## How it's tested

`TestFieldArithmetic` runs every operation against `math/big` on a set of
inputs chosen to stress the weak reduction: 0, 1, the fold constant, `p − 1`,
`p`, `p + 1`, `2³⁸⁴ − 1`, limbs that are all zeros or all ones, and random
values. It also checks that results don't depend on the output aliasing an
input. The [first review](../sources/implementation-review.md) derived
the carry bounds by hand for the earlier prime and the earlier,
multiply-accumulate form of the product. The two-chain form was reviewed
separately ([verification status](../verification/status.md)).

`Mul`, `Square`, `Add`, `Sub`, `Negate`, `MulInt` and `Normalize` are also
proven in Lean to return the right residue modulo `p`, for a model extracted
from this file ([limb proofs](../verification/limb-proofs.md)).
