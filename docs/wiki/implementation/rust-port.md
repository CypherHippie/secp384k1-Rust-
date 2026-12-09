---
title: The Rust port
type: implementation
updated: 2026-12-06
sources: [Cargo.toml, src/lib.rs, src/field.rs, src/scalar.rs, src/modinv.rs, src/ct.rs, src/schnorr.rs, src/tests/go_vectors.rs, tests/vectors/go_reference.txt, reference-go/cmd/genvectors/main.go]
---

# The Rust port

The implementation in `src/` is a port of the Go package, kept in
`reference-go/`. The limb algorithms are the same, step for step, so the
constants, the cross-checks and the Lean model of the limb arithmetic still
describe the same computation. The other implementation pages in this wiki
were written against the Go code. Read them as a description of the
algorithm, and use this page for what changed.

## Layout

| Go | Rust |
|---|---|
| `field.go` | `src/field.rs` |
| `scalar.go` | `src/scalar.rs` |
| `modinv.go` | `src/modinv.rs` |
| `group.go` | `src/group.rs` |
| `ecmult.go` | `src/ecmult.rs` |
| `ct.go`, `lookup_generic.go` | `src/ct.rs` |
| `schnorr.go`, `crypto/sha512` | `src/schnorr.rs`, `src/sha384.rs` |
| `curvesearch/` on `math/big` | `curvesearch/` on `curvesearch::bigint` |
| `cmd/k384` | `cmd/k384` |
| `limbmodel/` | not ported, see below |
| `lookup_simd_arm64.go` | not ported, see below |

## What stayed the same

The carry chains, the fold constants, the 18-batch constant-time safegcd
with its signed 62-bit limbs, the wNAF recoding, the shared-z table, the
complete-addition formulas and the Schnorr construction are unchanged.
Signatures are byte-identical to the Go output. That is checked, not assumed:
`tests/vectors/go_reference.txt` holds 338 lines produced by
`reference-go/cmd/genvectors` (field and scalar products, inverses, square
roots, fixed-base, variable-base and double-base multiplications, and 60
Schnorr key, signature and public key triples), and
`src/tests/go_vectors.rs` replays all of them. The `k384` commands also
produce the same output as the Go tool for `verify`, `params`, `lean` and a
search over `c <= 600000`, compared with `diff` when the port was made.

## What changed

**No dependencies.** The build environment had no registry access, and a
crypto crate with zero dependencies is easier to audit. SHA-384 is
implemented in `src/sha384.rs` and checked against the FIPS 180-4 vectors,
the million-`a` vector, every padding boundary, and the Go standard library
through the signature vectors. Go's `math/big` is replaced by
`curvesearch::bigint`, a sign-and-magnitude integer with Knuth division,
Tonelli-Shanks and Miller-Rabin. It is the test oracle for everything, and
it is itself checked by reproducing the published secp256k1 order, `beta`,
`lambda` and split bound. It is slow and not constant time, and is never
used on a secret.

**Types.** `PublicKey` can only come from `PublicKey::from_bytes` or a
`PrivateKey`, so the zero-value key that the Go code has to defend against
in `Verify` cannot exist. `PrivateKey` is neither `Clone` nor `Copy`, prints
a placeholder for `Debug`, and wipes its scalar on drop. `sign` returns a
`Result` instead of panicking on a zero nonce. `sign_verified` is new: it
verifies the signature before releasing it. `Scalar` and `FieldVal` print a
placeholder too, since either can hold a secret.

**Constant-time hygiene.** Masks built from carries and comparisons pass
through `core::hint::black_box`, the same value barrier `subtle` uses, to
discourage LLVM from turning them back into branches. Temporaries on the
signing path (the key bytes, the aux hash, the nonce, the projective
accumulator, the table entries) are overwritten with volatile writes. The
one `unsafe` block in the crate is in `src/zeroize.rs` and everything else
is under `#![deny(unsafe_code)]`. See the caveats below.

**One squaring body.** Go keeps two copies of the 21-product squaring, one
fused with the reduction, to help its register allocator. LLVM inlines
`sqr6` into `reduce` and does that itself, so Rust has one copy and the
test that pinned the two copies together is now a test that `square()`
agrees with `mul`.

**Accumulators.** The hand-written signed 128-bit type of `modinv.go` is
Rust's `i128`.

**Overflow checking.** Where the Go code relies on a carry bound that its
comments prove (for example the final `r[0] += cc*c` of `fold_carry`), the
Rust code uses a plain `+`. Release builds wrap, as Go does, and the test
profile turns overflow checks on, so a bound that fails panics in the tests
instead of passing silently.

## What was not ported

**`limbmodel` and `k384 limbs`.** The tool that turns the limb code into
Lean definitions parses Go with `go/parser` and runs it symbolically. A
Rust counterpart would need a Rust parser, and the workspace has no
dependencies to borrow one from. `k384 limbs` prints a pointer to the Go
tool and exits. The consequence matters: the nineteen Lean theorems about
the limb code are theorems about the model extracted from the Go source. The
Rust code carries the same algorithm, and its equivalence to the model is
established by testing against the oracle and the Go vectors, not by proof.
Regenerating `lean/K384/Limbs/Gen.lean` still needs Go.

**The NEON lookup.** `lookup_simd_arm64.go` needs Go's experimental `simd`
package. The Rust lookup is the portable masked scan. A target-specific
version would need `unsafe` intrinsics, which this crate avoids.

## Measured

Same machine, same day, Rust 1.97 and Go 1.24, no assembly in either:

| Operation | Rust | Go |
|---|---:|---:|
| Field multiplication | 26.4 ns | 38.9 ns |
| `scalar_mult` | 83.9 µs | 83.0 µs |
| `double_scalar_mult` | 106.7 µs | 111.5 µs |
| Schnorr verify | 112.3 µs | 118.7 µs |
| Schnorr sign | 51.1 µs | 67.9 µs |

The machine is a shared 2.1 GHz Xeon, so the ratios mean more than the
times. Nobody compared the two on the Apple M4 Max of the
[benchmarks page](benchmarks.md).

## Caveats

The constant-time claim is the same as for the Go code, and no stronger:
written to be constant time, not measured. Rust and LLVM make no promise
about branches, `black_box` is documented as best effort, and nobody has
inspected the generated assembly of the Rust build or timed it. The
masks inside the divstep loop are not barriered, since a barrier in each of
its 1116 iterations would cost more than the compiler is likely to undo.
The wipe covers the memory it names, not copies the compiler made in
registers or spilled to the stack. See [constant-time](constant-time.md).

The tests ran on x86-64 only. Nothing was run on a 32-bit or big-endian
target, and the code assumes 64-bit limbs.
