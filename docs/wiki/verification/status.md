---
title: Verification status
type: verification
updated: 2026-12-07
sources: [docs/raw/2026-12-06-second-review.md, lean/K384/Limbs/Field.lean, lean/K384/Limbs/Scalar.lean, reference-go/limbmodel_test.go, lean/K384/Main.lean, lean/K384/SplitReciprocal.lean, reference-go/cmd/k384/main.go, reference-go/secp384k1_test.go, lean/Audit.lean, verify.gp, docs/raw/2026-12-05-implementation-review.md]
---

# Verification status

Three tools check the project's claims: the Go tooling (`k384` and the
tests), the Lean 4 project, and a PARI/GP script. This page says which claim
rests on which.

## The matrix

| Claim | Go | Lean 4 + mathlib | PARI/GP |
|---|---|---|---|
| Main curve: p, n prime | probabilistic | **proven** | proven (`isprime`) |
| Main curve: group order = n, cofactor 1 | CM + order-n point | **proven** | CM count, and Hasse + random points |
| Main curve: twist order = 3·m | checked | **proven** | CM count, and Hasse + random points |
| Main curve: m is a 383-bit prime | probabilistic | no | proven (`isprime`) |
| Main curve: field fold, β, λ, lattice, split below 2¹⁹² | checked | **proven** | checked |
| Main curve: the split as the Go code computes it stays below 2¹⁹² | tested | **proven** | no |
| Main curve: embedding degree is n − 1 | checked, given the factors of n − 1 | **proven** | checked, given the factors of n − 1 |
| Main curve: field and scalar limb arithmetic (19 functions) returns the right residues | differential tests | **proven**, for a model extracted from the Go | no |
| Main curve: the rest of the limb code matches `math/big` | differential tests | no | no |
| b = 11 curve: p, n prime, group order, twist | as the Go column above | no | as the PARI column above |
| b = 11 curve: field fold, β, λ, lattice, split below 2¹⁹² | checked | **proven** | checked |
| Smallest-c: p, n prime, group order, twist = 9 × P381 | as the Go column above | no | as the PARI column above |
| Smallest-c: field fold, β, λ, lattice, split below 2¹⁹² | checked | **proven** | checked |
| Lean-certified: p, n prime | probabilistic | **proven** (Lucas-Pratt) | proven (`isprime`) |
| Lean-certified: group order = n, cofactor 1 | CM + order-n point | **proven** | CM count, and Hasse + random points |

The curve pages are [secp384k1](../curves/secp384k1.md),
[b = 11](../curves/twist-optimal-b11.md),
[smallest-c](../curves/smallest-c.md) and
[Lean-certified](../curves/lean-certified.md).

## The Rust port

The "Go" column above names the Go tooling and tests. The Rust crate adds its
own tests, which check every arithmetic routine against an independent
big-integer oracle and replay 338 vectors from the Go reference
([Rust port](../implementation/rust-port.md)). That makes the Rust and Go
implementations agree on every vector tried, and says nothing new about the
curve. The Lean limb theorems are about the model extracted from the Go
source. For the Rust code they are evidence by analogy (same algorithm,
same tests), not proof.

## What the entries mean

"Probabilistic" is `math/big`'s Baillie-PSW test plus 64 Miller-Rabin
rounds. No composite is known to pass Baillie-PSW, but it isn't a proof.

"CM + order-n point" is the argument on the
[CM page](../concepts/cm-order-computation.md): `n` is one of the six orders
the theory allows, `n` is prime, and a finite point is killed by `n`. Given
that `p` and `n` are prime, this part is exact.

"Checked" means `go run ./cmd/k384 verify` (Go column) or `verify.gp`
(PARI column) recomputes the value and compares it, and exits non-zero on a
mismatch.

"Proven" in the Lean column means a theorem covered by `lean/Audit.lean`.
See [Lean proofs](lean-proofs.md). "Proven, for a model extracted from the
Go" means the theorems are about Lean definitions that a Go program
generates from the source, and the step from source to definitions is tested
and not proven ([limb proofs](limb-proofs.md)). In the PARI column it means `isprime`,
which runs APR-CL or ECPP and returns a proven answer, though the proof
isn't written out as a certificate anyone else can check.

"CM count" is PARI's `ellcard`. For a curve with `j = 0` it uses the same
CM formula the Go tools do, so it is a second implementation of that
argument and not a different argument. The original write-up described this
as an SEA point count. It isn't one: `ellsea` on these curves returns in
under a millisecond.

"Hasse + random points" is the check in `verify.gp` that doesn't use CM.
Eight random points are killed by the claimed order `N`, at least one isn't
killed by `N/q` for the large prime `q` dividing `N`, and `N` is the only
multiple of `q` in the Hasse interval. So the group order is `N`.

## What was actually run on 2026-12-05

`go test ./...` passes, with and without `GOEXPERIMENT=simd`.
`go run ./cmd/k384 verify` passes all 27 checks. `gp -fq verify.gp`
(PARI/GP 2.19.1) passes for all four curves and for the embedding degree.
The Lean project builds on Lean 4.26.0 with mathlib v4.26.0 (3,107 jobs),
and the audit's 62 lines show only `propext`, `Classical.choice` and
`Quot.sound`, with no `sorryAx`.

## The reviews

Two internal review passes have gone over the Go code. Neither was an external audit.

The [first](../sources/implementation-review.md), on 2026-12-05, covered the
original limb implementation and the README's mathematical claims, when the
code targeted the smallest-c prime. It found no correctness bug.

The [second](../sources/second-review.md), on 2026-12-06, covered what was
added afterwards: the two-chain multiplication and reduction, both safegcd
inverses, the complete-addition signing path, and the Schnorr scheme.

## What none of this covers

The checks establish the arithmetic. They are not a cryptographic assessment
of the curve. The signing path is written to be constant time and has been tested on x86-64 virtual machines only. And the Schnorr scheme has no outside test vectors. See
[open questions](../open-questions.md).

## Added 2026-12-07

Rust-side checks: [constant-time testing](constant-time-testing.md) (one
machine), [Rust to Lean conformance](rust-lean-conformance.md) (testing, not
proof), and the [audit brief](audit-brief.md) (no audit done).


## Run on 2026-12-07 after the source review

The Lean project was built from source (no mathlib cache) on Lean 4.26.0 with
the manifest's mathlib revision: 3,107 jobs, no errors. `Audit.lean` printed 62
results with no `sorryAx`. A separate traversal from all 3,548 constants in the
K384 modules reached only `propext`, `Quot.sound` and `Classical.choice`.
`scripts/check.sh` passed apart from its Lean step (run separately) and PARI/GP,
which was not installed and was not run. `Gen.lean` matched a fresh extraction
from the Go. See [constant-time testing](constant-time-testing.md) for the
Valgrind and timing results. No proof about the Rust was produced.

## Additional source review on 2026-12-07

The current Rust constants were cross-checked against `K384.Main` by
[`scripts/audit_parameters.py`](../../../scripts/audit_parameters.py), using
separate Python integer and affine-point arithmetic. The source-level findings
and their limitations are recorded in
[`docs/audit/SOURCE_REVIEW.md`](../../audit/SOURCE_REVIEW.md). This
work is not a third-party cryptographic audit and does not change the proof
status of Rust: the formal boundary remains as described in
[`Rust-to-Lean traceability`](../../audit/RUST_LEAN_TRACEABILITY.md).
