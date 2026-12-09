---
title: Lean proofs
type: verification
updated: 2026-12-05
sources: [lean/K384.lean, lean/K384/Main.lean, lean/K384/MainEmbedding.lean, lean/Audit.lean, lean/K384/Primes.lean, lean/K384/Multiple.lean, lean/K384/Group.lean, lean/K384/Preferred.lean, lean/K384/TwistOptimalB7.lean, lean/K384/TwistOptimal.lean, docs/raw/2026-12-04-k384-lean-readme.md, reference-go/cmd/k384/lean.go]
---

# Lean proofs

The `lean/` directory is a Lean 4 project pinned to Lean 4.26.0 and mathlib
v4.26.0. It has four groups of proofs: a group-order proof for the
Lean-certified curve, GLV proofs for the other three curves, a group-order
proof and a proof about the Go split for the main curve, and proofs about
the 64-bit limb code, which have [their own page](limb-proofs.md).

## The full proof, for one curve

For the [Lean-certified curve](../curves/lean-certified.md) the project
proves everything a set of domain parameters claims. The group in every
statement is mathlib's group of nonsingular affine points plus the point at
infinity.

| Theorem | Statement | File |
|---|---|---|
| `p_prime`, `n_prime` | both moduli are prime | `K384/Primes.lean` |
| `generator_mul` | `n·G = 0` | `K384/Multiple.lean` |
| `generator_order` | `G` has order exactly `n` | `K384.lean` |
| `group_order` | the group has exactly `n` elements | `K384.lean` |
| `cofactor_one` | the cofactor is 1 | `K384.lean` |

Primality uses Lucas-Pratt certificates: a witness of full multiplicative
order, the complete factorization of the predecessor, and a recursive proof
that each factor is prime.

The generator order uses a 2,000-line addition chain from `G` to `n·G`. Each
step supplies the slope of the line, so Lean only has to check a
multiplication identity instead of computing a modular inverse in the kernel.

The group order avoids Hasse's theorem. Each affine point is encoded by its
x-coordinate and one bit, so the group has at most `2p + 1` elements. It's a
positive multiple of `n` by Lagrange, and `2p + 1 < 2n` leaves only `n`.
That inequality needs `n > p`, which is why this proof exists for this curve
and not the others (the curve page explains the constraint).

## The GLV proofs, for three curves

For the [main curve](../curves/secp384k1.md), the
[smallest-c curve](../curves/smallest-c.md) and the
[b = 11 curve](../curves/twist-optimal-b11.md), the project proves the
integer facts that the fast arithmetic relies on:

| Theorem | Statement |
|---|---|
| `field_fold` | `lo + 2³⁸⁴·hi ≡ lo + c·hi (mod p)` |
| `cube_roots` | `β³ ≡ 1 (mod p)` and `λ³ ≡ 1 (mod n)`, neither equal to 1 |
| `lattice_det` | the basis determinant is `n` |
| `lattice_kernel` | both basis vectors satisfy `u + λv ≡ 0 (mod n)` |
| `reconstruct` | `k₁ + λ·k₂ ≡ k (mod n)` for every integer `k` |
| `split_bounds` | `|k₁| < 2¹⁹²` and `|k₂| < 2¹⁹²` for every integer `k` |

The files are `K384/TwistOptimalB7.lean` (main curve), `K384/Preferred.lean`
(smallest-c) and `K384/TwistOptimal.lean` (b = 11). The file names predate
the choice of main curve.

`split_bounds` is about exact nearest-integer rounding. The Go code rounds
through precomputed reciprocals, and the argument that the bound survives
that is in prose, not in Lean
([GLV](../concepts/glv-endomorphism.md)).

These proofs take `p`, `n`, `β` and `λ` as given integers. They don't prove
that `p` and `n` are prime, that `n` is the group order, or that `β` and `λ`
correspond on the curve. Those rest on the Go checks
([verification status](status.md)).

## Generated files

Two of the three GLV files are generated:

```sh
go run ./cmd/k384 lean -c 225114369 -b 7 -name TwistOptimalB7
go run ./cmd/k384 lean -c 3474933 -b 11 -name TwistOptimal
```

Run with `-c 464289 -b 7 -name Preferred`, the generator reproduces the
hand-written `Preferred.lean` exactly apart from its doc comment, which is
the evidence that the template is faithful.

## Running them

```sh
cd lean
lake exe cache get Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point Mathlib.NumberTheory.LucasPrimality Mathlib.Tactic.ReduceModChar Mathlib.Tactic.NormNum.Prime Mathlib.Tactic.LinearCombination Mathlib.Tactic.Linarith Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic Mathlib.NumberTheory.LegendreSymbol.ZModChar Mathlib.Tactic
lake build
lake env lean Audit.lean
```

The audit lists the axioms each theorem depends on. On 2026-12-05 all 62
lines showed only `propext`, `Classical.choice` and `Quot.sound`, or fewer.
No file contains `sorry`, `native_decide` or an `axiom` declaration.

## The main curve: group order

`K384/Main.lean` proves, with no hypotheses in the statements:

| Theorem | Statement |
|---|---|
| `p_prime`, `n_prime` | `p` and `n` are prime |
| `generator_order` | `G = (1, Gy)` has order `n` |
| `group_order` | the curve has exactly `n` points |
| `cofactor_one` | the cofactor is 1 |
| `twist_group_order` | `y² = x³ − 7` has exactly `3·m` points, with `m = (2p + 2 − n)/3` |
| `embedding_degree` | the order of `p` modulo `n` is `n − 1` |

The proof for the [Lean-certified curve](../curves/lean-certified.md) needs
`n > p`, which fails here. This one goes a different way, and never uses
Hasse's theorem.

**Counting the curve and its twist together.** `Count.lean` writes the point
count as a sum of quadratic characters. For `p ≡ 3 (mod 4)`, `−1` is a
non-residue, so `y² = x³ − 7` is the quadratic twist, and each `x` gives two
points in total across the two curves. With the two points at infinity that
is `2p + 2`. The same sum bounds a single curve by `2p + 1`.

**Scalar multiplications as checked chains.** `Chain.lean` defines addition
chains whose steps are integer congruences modulo `N`, each carrying its
slope and the inverse of the slope's denominator. `Reach.sound` interprets
a chain in mathlib's point group for every prime dividing `N`. Three
generated chains show that `n` kills `G`, that `m` kills a point on the
twist, and that `p` kills a point of `y² = x³ + 5` modulo `n`.

**`n` is prime, without factoring `n − 1`.** A Lucas-Pratt certificate
needs the factorization of `n − 1`, and PARI/GP didn't find it in 15
minutes. `EllipticPrime.lean` proves a Goldwasser-Kilian criterion instead:
if a curve modulo `N` has a point killed by a prime `q > 2√N + 1`, then `N`
is prime, because over the smallest prime factor of a composite `N` the
curve would have too few points to hold a point of order `q`. The curve
used is the [2-cycle partner](../concepts/two-cycle.md), `y² = x³ + 5`
modulo `n`, and the prime is `p`. So the two primes certify each other in
one direction: `p` by Lucas-Pratt (`p − 1` factors easily), then `n` from
`p`.

**Pinning the order.** The curve's order is a multiple of `n`, and
`2p + 2 < 3n` leaves only `n` and `2n`. If it were `2n`, the twist would
have `3m − n` points, and the twist point's order, which divides `m`, would
have to divide `gcd(m, n) = 1`. So the order is `n` and the twist has `3m`.
The primality of `m` isn't needed and isn't proven.

**The embedding degree.** The embedding degree is the multiplicative order
of `p` modulo `n`. It divides `n − 1`, and `embedding_degree` proves it
equals `n − 1`, the largest value possible. The proof needs the complete
factorization of `n − 1`:

```text
n − 1 = 2⁴ · 3 · 167 · 41659816547 · 183754352803275497638628622673
        · 642104387956438100322252792068265028447413169676402686388923165947313961
```

PARI/GP's `factor` didn't finish on the 112-digit cofactor. GMP-ECM split it
in seconds. `MainEmbedding.lean` carries a Lucas-Pratt certificate for each
prime factor, and the theorem checks that `p^(n−1) = 1` and
`p^((n−1)/q) ≠ 1` modulo `n` for each prime `q`. With the factorization
known, `n` could now also get a direct Lucas-Pratt certificate. The
elliptic-curve proof above was written before it was, and it stays.

`scripts/gen_main.py` regenerates the certificate for `p`, the three chains
and the embedding-degree file. It needs PARI/GP.

## The main curve: the split the Go code computes

The GLV files above prove the bound for exact rounding. The Go code rounds
through precomputed reciprocals ([GLV](../concepts/glv-endomorphism.md)).
`K384/SplitReciprocal.lean` models that computation over the integers, with
the same constants `g1`, `g2` as `ecmult.go`, and proves `split_lambda`: for
every `0 ≤ k < n` both magnitudes are below 2¹⁹² and the signed halves
satisfy `k₁ + λ·k₂ ≡ k (mod n)`.

The one modelling step is that `mulShift576` is taken to be
`⌊(k·g + 2⁵⁷⁵)/2⁵⁷⁶⌋` as an integer. The Go function drops a carry out of
its fourth limb, which can't occur because the quotient is far below 2²⁵⁶.
That correspondence between the limb code and the integer formula is argued,
not proven.

## What's still not formalized

The limb code outside the nineteen functions on the
[limb proofs](limb-proofs.md) page: the inverse, the square root, the group
law, the multiplication algorithms and Schnorr are tied to the mathematics
by differential tests against `math/big`. The limb proofs themselves rest on
an extractor that Lean doesn't check. Group-order proofs for the
[smallest-c](../curves/smallest-c.md) and
[b = 11](../curves/twist-optimal-b11.md) curves would follow the main
curve's route with new generated files, and haven't been done.
