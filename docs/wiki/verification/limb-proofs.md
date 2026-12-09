---
title: Lean proofs of the limb arithmetic
type: verification
updated: 2026-12-05
sources: [reference-go/limbmodel/limbmodel.go, reference-go/limbmodel_test.go, reference-go/field.go, reference-go/scalar.go, lean/K384/Limbs/Prim.lean, lean/K384/Limbs/Gen.lean, lean/K384/Limbs/Basic.lean, lean/K384/Limbs/Mul.lean, lean/K384/Limbs/Sqr.lean, lean/K384/Limbs/Field.lean, lean/K384/Limbs/Scalar.lean, lean/Audit.lean]
---

> **Rust port.** This page was written against the Go implementation, now in
> `reference-go/`. The Rust crate runs the same algorithm, so the description
> holds. Function names are Go's (`mulAdd`, `scalarBaseMultCT`) and are
> `snake_case` in Rust. What changed is on the [Rust port page](../implementation/rust-port.md).

# Lean proofs of the limb arithmetic

The other [Lean proofs](lean-proofs.md) are about integers and the curve.
The proofs on this page are about the 64-bit code itself: for nineteen
functions of `field.go` and `scalar.go`, Lean proves that the words the
function returns stand for the right number. They cover multiplication,
squaring and reduction modulo `p`, the other field operations, and all of
the scalar arithmetic modulo `n` that `Scalar.Mul`, `Add`, `Negate` and `Sub`
perform.

## How the Go code gets into Lean

Lean doesn't read Go. The package `limbmodel` reads `field.go` and
`scalar.go` with `go/ast` and runs each function symbolically, with one
unknown per input word. The limb code is straight-line: its loops have
constant bounds, so they unroll, and it has no branch on data. What comes out
is the list of 64-bit operations the function performs, in order, and that
list prints as a Lean definition: a chain of `let` bindings over the natural
numbers that returns a tuple of words.

```sh
go run ./cmd/k384 limbs > lean/K384/Limbs/Gen.lean
```

A call from one extracted function to another stays a call, so `fieldMul`
is `reduce` applied to `mul6`, as in the Go. A call to any other helper, such
as `mulAdd`, is followed and inlined.

The operations are fifteen one-line definitions in `Limbs/Prim.lean`. A word
is a natural number below 2⁶⁴. `mulHi` and `mulLo` are the two results of
`bits.Mul64`, `addLo` and `addCy` those of `bits.Add64`, `subLo` and `subBw`
those of `bits.Sub64`. The rest are Go's wrapping `+`, `-`, `*` and unary
`-`, the two shifts, and `|`, `&`, `^`.

## What is proven

Every theorem assumes only that the inputs are words, unless the table says
more. "Stands for `v` modulo `p`" is the weakly reduced form the
[field code](../implementation/field-arithmetic.md) uses: six words whose
value is congruent to `v`, not necessarily below `p`.

| Go function | Theorem | Statement |
|---|---|---|
| `mul6` | `mul6_spec` | the twelve words are exactly `a·b` |
| `sqr6` | `sqr6_spec` | the twelve words are exactly `a²` |
| `foldCarry` | `foldCarry_spec` | stands for `r + c·2³⁸⁴` modulo `p`, given `(c + 1)·225114369 ≤ 2⁶⁴` |
| `reduce` | `reduce_spec` | stands for the 768-bit input modulo `p` |
| `FieldVal.Mul`, `Square` | `fieldMul_spec`, `fieldSqr_spec` | stands for `a·b`, `a²` modulo `p` |
| `FieldVal.Add` | `fieldAdd_spec` | stands for `a + b` modulo `p` |
| `FieldVal.Sub`, `Negate` | `fieldSub_spec`, `fieldNeg_spec` | the result plus `b` is congruent to `a`; the result plus `a` is a multiple of `p` |
| `FieldVal.MulInt` | `fieldMulInt_spec` | stands for `a·k` modulo `p`, given `k·225114369 ≤ 2⁶⁴` |
| `FieldVal.Normalize` | `fieldNormalize_spec` | the value is exactly the input modulo `p` |
| `addD` | `addD_spec` | six words and a carry bit that hold `a + m·(2³⁸⁴ − n)` |
| `Scalar.reduceOnce` | `scalarReduceOnce_spec` | the value modulo `n`, for a 385-bit input below `2n` |
| `Scalar.reduceWide` | `scalarReduceWide_spec` | the 768-bit input modulo `n`, for any twelve words |
| `Scalar.Mul`, `Square` | `scalarMul_spec`, `scalarSqr_spec` | exactly `a·b mod n`, `a² mod n`, for any six-word inputs |
| `Scalar.Add` | `scalarAdd_spec` | exactly `(a + b) mod n`, for `a, b < n` |
| `Scalar.Negate` | `scalarNeg_spec` | exactly `(n − a) mod n`, for `a < n` |
| `Scalar.Sub` | `scalarSub_spec` | exactly `(a + n − b) mod n`, for `a, b < n` |

`lean/Audit.lean` prints the axioms of all nineteen. Each depends only on
`propext`, `Classical.choice` and `Quot.sound`.

The proofs follow the code. Each one names the bindings of the definition,
turns every `bits.Add64` or `bits.Mul64` pair into one linear equation such
as `lo + 2⁶⁴·carry = a + b + c`, and hands the equations to `omega`. Lemmas
whose names end in `_rel` or that describe one row or one step
(`mul_row`, `mulAdd4`) are stated over a run of consecutive bindings, so one
lemma serves every place the Go code repeats a pattern. The carries that the
code drops are each shown to be zero.

## What the proofs found

One comment was wrong. `foldCarry` documented its precondition as
`c·fieldC < 2⁶⁴`. With only that, the proof of its last step doesn't go
through: after a wrap, the low limb can be as large as `c·fieldC − 1`, and
adding `fieldC` once more needs `(c + 1)·fieldC ≤ 2⁶⁴`. Every caller meets
the correct bound: `reduce` passes a `c` below 2²⁹, and `MulInt` passes at
most `k − 1` for a `k` with `k·fieldC ≤ 2⁶⁴`. So no result was ever wrong.
The comment in `field.go` now states the bound the proof uses.

The bounds in the comments of `reduceWide` held. The proof uses a weaker
bound on the seventh limb than the comment's "below 9" (it shows at most
19), which is still far more room than the last two folds need.

## What this rests on

The theorems are about `Gen.lean`. That they say something about the
compiled Go rests on three things that Lean doesn't check.

**The extractor.** `limbmodel` is about 1,200 lines of Go that interpret Go
syntax. It handles only the constructs the limb code uses and panics on
anything else. Two tests tie it down. `TestLimbModel` evaluates each
extracted function on 5,000 inputs and compares every output word with the
compiled function; the evaluation follows the definitions of the Lean
primitives over `math/big` integers and never uses Go's own 64-bit
arithmetic. `TestLimbModelLeanCurrent` fails if `Gen.lean` is not what the
extractor produces from the source as it stands, so the Go can't change
without the model changing with it.

**The primitives.** That `bits.Mul64` returns `x·y / 2⁶⁴` and
`x·y mod 2⁶⁴`, and so on for the other fourteen, is the meaning of Go and is
read off, not proven.

**No aliasing.** The model treats every pointer argument as distinct memory.
The Go API allows `f.Mul(f, f)`. The tests check aliased calls of the field
`Mul` and `Sub` and of the point operations
([field arithmetic](../implementation/field-arithmetic.md)), and no other
function. The proofs say nothing about aliased calls.

## What isn't covered

The byte conversions, comparisons and selects of `field.go` and `scalar.go`.
The [safegcd inverse](../implementation/inversion.md) and the square root.
`mulShift576` and the GLV split at the limb level
([Lean proofs](lean-proofs.md) has the integer-level proof of the split).
The group law, the multiplication algorithms and the Schnorr code. None of
these are straight-line word arithmetic in the same way, and the extractor
would need loops over data, memory and control flow to reach them.

## Goose and Perennial

[Perennial](https://github.com/mit-pdos/perennial) is a program logic for Go
built on Iris, and its Goose tool translates Go source to a Lean term that
Perennial gives a semantics to. It would replace the extractor above with a
translator that models memory, aliasing and control flow, which removes the
second and third caveats of the previous section and reaches the code this
page doesn't cover.

A trial on 2026-12-05, with Perennial at commit `e52e490`, ran Goose on the
root package unchanged. It translated everything except eleven statements:
ten struct assignments between two memory locations (seven in `group.go`,
two in `ecmult.go`, one in `scalar.go`), which Goose refuses because the Go
compiler doesn't promise copy semantics when the two sides overlap, and one
package-level initializer in `schnorr.go`. All of `field.go` translated as
written. With errors ignored the output is an 8,862-line Lean module with 90
function bodies, and Perennial ships a translation of `math/bits` with a
proven specification for `Mul64`.

What a real link would take: Perennial pins Lean 4.36.0 and iris-lean where
this project pins Lean 4.26.0 and mathlib, so the two don't build together
today. Each function would then need a weakest-precondition proof that
relates its translated body, with its loads and stores, to the arithmetic
statement proven here. The arithmetic lemmas would carry over. That is a
project of its own and hasn't been started.
