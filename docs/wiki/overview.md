---
title: Overview
type: overview
updated: 2026-12-05
sources: [docs/raw/2026-12-04-k384-writeup.md, docs/raw/data, reference-go/cmd/k384/main.go]
---

# Overview

SEC 2 defines Koblitz-style curves `y² = x³ + b` at 160, 192, 224 and 256
bits, and Bitcoin uses the last one, secp256k1. It never defined one at 384
bits. At that width it only has secp384r1 (NIST P-384), which has no cheap
endomorphism. This project asks what a secp384k1 would be, and answers with
parameters, proofs and code.

The work started as a write-up and a Lean project under `docs/k384` on a
btcd branch ([source summary](sources/original-writeup.md)). That write-up
proposed `p = 2³⁸⁴ − 464,289`. A wider search here then found a prime with a
strictly better twist under a rule with no arbitrary cutoff, and the project
adopted it as the main curve.

## Where things stand

The main curve is [secp384k1](curves/secp384k1.md): `y² = x³ + 7` over
`p = 2³⁸⁴ − 225,114,369`. It has a 384-bit prime group order, cofactor one,
`p ≡ 3 (mod 4)`, generator `G = (1, √8)`, and a quadratic twist of order
3 times a 383-bit prime, which is the best [twist](concepts/twist-security.md)
a curve of this shape can have.

Three other candidates stay documented because each is first under a
different [selection rule](concepts/selection-rules.md): the
[smallest-c curve](curves/smallest-c.md) from the original write-up, a
[twist-optimal curve with b = 11](curves/twist-optimal-b11.md), and the
[Lean-certified curve](curves/lean-certified.md) whose group order is fully
proven.

Every one of these curves has the [GLV endomorphism](concepts/glv-endomorphism.md),
and the main curve keeps the rest of the
[libsecp256k1 techniques](concepts/libsecp256k1-techniques.md) too. The Go
package in the repo root implements it with
[six-limb field arithmetic](implementation/field-arithmetic.md) and an
[interleaved wNAF multiplication](implementation/point-multiplication.md),
[safegcd inversion](implementation/inversion.md), and
[Schnorr signatures](implementation/schnorr.md) with a
[constant-time signing path](implementation/constant-time.md). Timings on an
M4 Max are on the [benchmarks](implementation/benchmarks.md) page, and what
Go's experimental SIMD package did and didn't buy is on the
[SIMD](implementation/simd.md) page.

What's been checked, and by what, is on the
[verification status](verification/status.md) page. What hasn't been done is
on [open questions](open-questions.md). The short version: the main curve's
group order and both primes are proven in Lean, the field and scalar limb
code is proven correct for a model extracted from the Go
([limb proofs](verification/limb-proofs.md)) and the rest of the limb code is
tied to the mathematics by differential tests, the curve has had no outside
cryptographic
review, and the signing path is written to be constant time but hasn't been
measured.

## How the pieces fit

The search doesn't count points. It uses the
[CM structure](concepts/cm-order-computation.md) of `y² = x³ + b` to read off
all six possible group orders from one decomposition of `p`, which is what
made scanning a billion values of `c` practical. The same structure gives
the [floor of 3](concepts/twist-security.md) on the twist cofactor and the
[2-cycle partner](concepts/two-cycle.md) of each curve. A side result is a
[check of how SECG picked its primes](concepts/secg-selection-rule.md).
