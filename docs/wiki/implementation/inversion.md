---
title: Modular inversion (safegcd)
type: implementation
updated: 2026-12-06
sources: [reference-go/modinv.go, reference-go/modinv_test.go, reference-go/field.go, reference-go/scalar.go]
---

> **Rust port.** This page was written against the Go implementation, now in
> `reference-go/`. The Rust crate runs the same algorithm, so the description
> holds. Function names are Go's (`mulAdd`, `scalarBaseMultCT`) and are
> `snake_case` in Rust. What changed is on the [Rust port page](rust-port.md).

# Modular inversion (safegcd)

`modinv.go` computes inverses modulo `p` and modulo `n` with the
Bernstein-Yang divsteps, the method libsecp256k1 switched to in its
`modinv64`. It replaces the Fermat exponentiations the package started with.
Timings are on the [benchmarks](benchmarks.md) page.

## The method

A divstep is one step of a binary gcd on a pair `(f, g)` with `f` odd, plus a
small counter `delta` that decides which branch to take. After enough steps
`g` is zero and `f` is plus or minus the gcd. Tracking how the steps
transform a second pair `(d, e)`, which starts at `(0, 1)`, yields the
inverse of the input in `d`.

The steps only ever look at the low bits of `f` and `g`. So the code runs 62
of them on the low words alone, records what they did as a 2×2 matrix of
single-word integers, and then applies that matrix once to the full-width
`f`, `g`, `d` and `e`. Full-width values are seven signed limbs of 62 bits.

## Two drivers

| | `Inverse` | `InverseVar` |
|---|---|---|
| Driver | `modInv` | `modInvVar` |
| Batches | always 18 | until `g` is zero |
| Divstep | one bit at a time, masks only | skips runs of zero bits, clears up to 6 bits per step |
| Use | secrets | public values |

`InverseVar` is what verification and `Affine` use. `Inverse` is what the
signing path uses ([constant-time signing](constant-time.md)).

## Why 18 batches

Theorem 11.2 of Bernstein and Yang bounds the number of divsteps for inputs
of at most `d` bits, `d ≥ 46`, by `⌊(49d + 57)/17⌋`. For `d = 384` that is
1,110, and 18 batches of 62 give 1,116.

libsecp256k1 now starts `delta` at 1/2, which needs fewer steps (590 for 256
bits against 724). The bound for that variant came from a computation
specific to 256 bits. Nobody has run it for 384, so this code uses the
original variant, whose bound is a theorem for every size. Running that
computation for 384 bits would likely let the constant-time inverse drop a
few batches. It's on the [open questions](../open-questions.md) list.

## What changed from libsecp256k1

The port keeps the structure and changes the sizes: seven limbs instead of
five, and Go's `bits.Mul64` with a manual sign correction in place of C's
`__int128`. The top limb holds only 12 bits of a 384-bit value, so the
accumulators have more headroom than in the original.

## How it's tested

`TestInverse` checks both drivers, for both moduli, against `math/big`'s
`ModInverse` and against the Fermat inverses, which are kept in the code as
`inverseFermat` for exactly this purpose. The inputs are the usual edge
cases, random values, and the first 2,000 integers and their negations,
which end batches early or make them run long. Zero maps to zero in all
three.
