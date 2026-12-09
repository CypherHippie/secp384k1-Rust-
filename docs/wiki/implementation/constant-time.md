---
title: Constant-time signing path
type: implementation
updated: 2026-12-06
sources: [reference-go/ct.go, reference-go/lookup_generic.go, reference-go/lookup_simd_arm64.go, reference-go/modinv.go, reference-go/schnorr.go]
---

> **Rust port.** This page was written against the Go implementation, now in
> `reference-go/`. The Rust crate runs the same algorithm, so the description
> holds. Function names are Go's (`mulAdd`, `scalarBaseMultCT`) and are
> `snake_case` in Rust. What changed is on the [Rust port page](rust-port.md).

# Constant-time signing path

Most of the package is variable time, which is fine for verification. The
exception is the path a private key or a nonce travels: `NewPrivateKey` and
`Sign` in [Schnorr signatures](schnorr.md). That path is in `ct.go`.

**What the claim covers.** The code is written so that its sequence of field
operations, branches and memory addresses doesn't depend on secrets. Go
makes no promise that the compiler keeps it that way. The
[second review](../sources/second-review.md) scanned the arm64 assembly of
both builds and found no branch or memory index that depends on a secret,
which covers one compiler on one architecture. Nobody has measured timing
or power. Read "constant time" below as "written to be, and checked in the
assembly once", not "verified to be".

## Three pieces

**Complete addition.** The Jacobian formulas in
[point multiplication](point-multiplication.md) branch on the identity and
on equal inputs. The signing path uses homogeneous projective coordinates
and the complete formulas of Renes, Costello and Batina (2016, algorithm 8
for `a = 0`). One formula is valid for every pair of inputs, so there's
nothing to branch on. A mixed addition costs 11 multiplications and two
multiplications by the constant `3b = 21`.

**Masked table lookups.** `scalarBaseMultCT` uses the same fixed-base table
as `ScalarBaseMult`: every 4-bit digit at each of the 96 positions.
`baseLookup` reads all 15 entries of a row and keeps the one that matches,
by masking. A zero digit has no table entry, since the identity has no
affine form. For that case the lookup returns `(0, 0)`, the addition runs
anyway, and a mask throws its result away.

**Branch-free arithmetic underneath.** Field and scalar operations were
already written with masks instead of branches. The final conversion to
affine uses the fixed-length [safegcd inverse](inversion.md). `Z = 0` marks
the identity, and since that inverse maps zero to zero the conversion needs
no special case either.

## What it doesn't do

`sign` and `from_bytes` have no scalar blinding and no randomized projective
coordinates; [`sign_blinded`](blinding.md) adds both. The verifying half of
the package still branches freely, by design. How the claim was tested, and
the compiler-introduced branch that testing found, is on the
[constant-time testing](../verification/constant-time-testing.md) page.

## The lookup and SIMD

The table scan is the one place Go's experimental `simd` package helps. See
[SIMD](simd.md).

## How it's tested

`TestScalarBaseMultCT` compares against the variable-time `ScalarBaseMult`
on edge-case and random scalars, plus scalars with a single nonzero digit in
each of the 96 positions. `TestAddMixedComplete` runs the complete formula
on the cases the usual formulas treat specially: identity plus a point, a
point plus itself, and a point plus its negation.
