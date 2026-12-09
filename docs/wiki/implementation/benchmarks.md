---
title: Benchmarks
type: implementation
updated: 2026-12-06
sources: [reference-go/bench_test.go, reference-go/modinv_test.go, reference-go/schnorr_test.go]
---

> **Rust port.** This page was written against the Go implementation, now in
> `reference-go/`. The Rust crate runs the same algorithm, so the description
> holds. Function names are Go's (`mulAdd`, `scalarBaseMultCT`) and are
> `snake_case` in Rust. What changed is on the [Rust port page](rust-port.md).

# Benchmarks

## Conditions

Apple M4 Max, Go 1.27.3, `darwin/arm64`, pure Go with no assembly, measured
on 2026-12-06. The machine was running other jobs at the time (load average
around 6 on 16 cores), so each figure is the fastest of 15 runs:

```sh
go test -run xxx -bench . -benchtime 200ms -count 15 .
GOEXPERIMENT=simd go test -run xxx -bench . -benchtime 200ms -count 15 .
```

Treat the numbers as rough. The "before" column is the same suite on
2026-12-05, under a heavier load (around 12), so part of every improvement
in the table is the quieter machine. The rows where the code changed moved
far more than the rows where it didn't, which is the evidence that the
changes are real: `math/big` and P-384, which nothing here touched, moved
by 3 to 6 percent.

## Results

| Operation | 2026-12-05 | 2026-12-06 |
|---|---:|---:|
| Field multiplication | 27.1 ns | 15.4 ns |
| Field squaring | 21.8 ns | 13.4 ns |
| Field addition | 5.4 ns | 4.9 ns |
| Field inversion, constant time | 9.5 µs (Fermat) | 3.0 µs (safegcd) |
| Field inversion, variable time | n/a | 1.6 µs |
| Field square root | 9.3 µs | 5.6 µs |
| Scalar multiplication mod n | 78.6 ns | 65.3 ns |
| Scalar inversion, constant time | 38.5 µs (Fermat) | 3.1 µs (safegcd) |
| Scalar inversion, variable time | n/a | 1.6 µs |
| GLV split of one scalar | 343 ns | 289 ns |
| Point doubling (Jacobian) | 202 ns | 115 ns |
| Mixed addition (Jacobian + affine) | 349 ns | 204 ns |
| Full addition (Jacobian + Jacobian) | 465 ns | 279 ns |
| `ScalarBaseMult`, k·G | 30.8 µs | 18.2 µs |
| `ScalarMult`, k·P with GLV | 67.9 µs | 38.8 µs |
| k·P, same code without GLV | 108.7 µs | 60.5 µs |
| `DoubleScalarMult`, a·P + b·G | 79.1 µs | 46.5 µs |

The Fermat inverses are still in the code for testing. In this run they
took 5.8 µs (field) and 33.1 µs (scalar).

## Signatures

| Operation | Default build | `GOEXPERIMENT=simd` |
|---|---:|---:|
| Schnorr sign | 28.8 µs | 24.3 µs |
| Schnorr verify, key already parsed | 48.6 µs | 49.0 µs |
| Parse a public key (one square root) | 5.8 µs | 5.8 µs |
| Constant-time k·G | 28.1 µs | 24.0 µs |
| Constant-time table lookup, one row | 56.0 ns | 14.6 ns |

Verification doesn't use the vector code, so its two figures differ only by
noise. See [SIMD](simd.md) for what the experiment covered.

## Baselines from the same run

| Baseline | Time |
|---|---:|
| Field multiplication with `math/big` | 214 ns |
| k·P with the `math/big` double-and-add in `curvesearch` | 1,225 µs |
| NIST P-384 k·P, Go standard library | 226.4 µs |
| NIST P-384 k·G, Go standard library | 69.9 µs |

## Reading them

**Where the speedup came from.** Nearly all of it is
[field multiplication](field-arithmetic.md): adding each row of the product
as two plain carry chains instead of multiply-accumulate steps. Everything
above the field inherits that. The point formulas were then adjusted to
spend multiplications instead of additions, safegcd replaced the Fermat
inverses ([inversion](inversion.md)), and verification stopped allocating.

**GLV.** The [endomorphism](../concepts/glv-endomorphism.md) makes `k·P`
about 1.6 times faster than the same code without it (38.8 µs against
60.5 µs). The "without" figure comes from `scalarMultPlain`, which uses the
same tables and formulas with one full-length wNAF.

**Verification.** `a·P + b·G` costs 46.5 µs, 8 µs more than a single `k·P`,
because the generator streams ride on the same doublings and their tables
are precomputed ([point multiplication](point-multiplication.md)). A
[Schnorr](schnorr.md) verification adds two hashes and one variable-time
inversion to that.

**Against P-384.** The standard library's P-384 takes 226 µs for `k·P`.
The like-for-like comparison is constant-time fixed-base multiplication,
since both are constant-time code: 28.1 µs here against 69.9 µs, with the
caveat that the standard library's code is audited and this isn't. The
variable-time `k·P` at 38.8 µs isn't comparable to P-384's 226 µs in the
same way, since constant-time code pays for that, but it shows the room an
endomorphism and a verification-only code path give.

**Against `math/big`.** The limb code is about 14 times faster on a field
multiplication and about 32 times faster on a whole scalar multiplication.

## History

The suite on the [smallest-c curve](../curves/smallest-c.md), before the
move to the current prime, gave 71.4 µs for `k·P` with GLV and 79.9 µs for
`a·P + b·G`. The move changed neither beyond noise, which fits the
expectation that the size of the fold constant doesn't matter. The
2026-12-05 column above is the first run on the current prime.
