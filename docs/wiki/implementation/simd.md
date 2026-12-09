---
title: SIMD
type: implementation
updated: 2026-12-06
sources: [reference-go/lookup_simd_arm64.go, reference-go/lookup_generic.go]
---

> **Rust port.** This page was written against the Go implementation, now in
> `reference-go/`. The Rust crate runs the same algorithm, so the description
> holds. Function names are Go's (`mulAdd`, `scalarBaseMultCT`) and are
> `snake_case` in Rust. What changed is on the [Rust port page](rust-port.md).

# SIMD

Go 1.27 ships an experimental `simd` package, with `simd/archsimd` exposing
NEON on arm64. It only exists when building with `GOEXPERIMENT=simd`. We
tried it in two places. One was a clear loss and one a clear win.

## Field multiplication: no

NEON has no 64×64→128 multiply. The widest is 32×32→64, two per
instruction (`Uint32x4.MulWidenLo`). A 384-bit product in vector form
therefore needs 14 limbs of 28 bits and 196 partial products, against 36
for the scalar code with 64-bit limbs.

A test kernel that computed only the 27 column sums of that 14×14 product,
with no carry propagation, no reduction and no conversion from 64-bit limbs,
took about 69 ns on an M4 Max. The whole scalar product took about 17 ns at
the time and takes under 8 ns now ([field arithmetic](field-arithmetic.md)).
The kernel was not tuned, but a 4x to 8x gap on an incomplete operation left
nothing to tune towards. Apple's cores multiply 64-bit integers too well for
this to pay.

This would likely come out differently on x86-64 with AVX-512 IFMA, which
has a 52-bit multiply-accumulate across eight lanes. That wasn't tried,
since there was no such machine to measure on.

## Constant-time table lookup: yes

The [signing path](constant-time.md) reads all 15 entries of a table row and
keeps one by masking. That's pure load, AND and OR, which is what vector
units are for. `lookup_simd_arm64.go` does it two limbs at a time and is
built only with `GOEXPERIMENT=simd` on arm64. Every other build uses
`lookup_generic.go`.

The lookup went from about 57 ns to about 15 ns, and signing got about 13%
faster. Current figures are on the [benchmarks](benchmarks.md) page.

```sh
GOEXPERIMENT=simd go test ./...
GOEXPERIMENT=simd go test -run xxx -bench 'Schnorr|BaseLookup' .
```

Both builds run the same tests.
