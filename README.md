# secp384k1

A 384-bit analogue of Bitcoin's secp256k1: the curve `y² = x³ + 7` over a
pseudo-Mersenne prime field, with prime group order, cofactor one, and the same
cheap endomorphism that libsecp256k1 uses for its GLV speedup.

SEC 2 never defined a `secp384k1`. At this width it specifies secp384r1
(NIST P-384), which is a different curve. This repository explores a custom
Koblitz-style construction, checks its parameters through several independent
mathematical tools, and provides a limb-based Rust implementation. The original
Go implementation is kept in `reference-go/` as a differential reference. The
name is a working name, not a standards designation.

**Research software only. Do not use it for real keys, funds, or production
systems.** The curve and its BIP340-inspired SHA-384 Schnorr scheme have not
received an independent cryptographic audit. The signing implementation is
designed to avoid secret-dependent branches and table indices, and has been
tested for leaks on one machine only. `sign_blinded` adds scalar blinding and
randomized projective coordinates. Secret wiping is best-effort.
See [`SECURITY.md`](SECURITY.md) for the full security status and reporting
policy, the [2026-12-07 source review](docs/audit/SOURCE_REVIEW.md) for
current audit findings, and [open questions](docs/wiki/open-questions.md) for
remaining research work. The [Rust-to-Lean traceability note](docs/audit/RUST_LEAN_TRACEABILITY.md)
spells out what is proved and what is only tested. Like other elliptic-curve systems, this construction is not
post-quantum secure.

## Getting started

[RUNNING.md](RUNNING.md) walks through installing the tools, running the tests
and signing a first message on Linux, macOS and Windows.

## The curve


```text
p      = 2^384 - 225114369
       = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff29506ff
n      = 0xfffffffffffffffffffffffffffffffffffffffffffffffe267ad6b9071c17330362ea374cbd1d5136432c91592e0c71
b      = 7
Gx     = 0x1
Gy     = 0x74ca6fba6612e219b7e2e1100ca93b9ca808c90a692df81d671c842fceeaed9422614bee9aece32569bd9f8e6eef0065
beta   = 0x7096eccefa2057c85292100cf31e330d82ba2e5a7fa3ed0d44a178f27282f01b4b1ac1a17616e57647a1cf30efa78cfc
lambda = 0x1ed8c9e3ee45b84875020eea10bab47a8688231ff136628392fcfbfe630b58519d3a4d5bd879c1d4c5c7f45bb95b0608
```

The selection rule has no tunable number in it. Search `p = 2³⁸⁴ − c` in
increasing order of `c`, and require `p` prime, `p ≡ 7 (mod 12)`,
`y² = x³ + 7` to have a 384-bit prime order, and the quadratic twist to have
order 3 times a prime, which is the best any such curve can reach. The first
hit is `c = 225,114,369`. Its embedding degree is `n − 1`, the largest
possible. The [curve page](docs/wiki/curves/secp384k1.md) has
the full parameter set, and [selection rules](docs/wiki/concepts/selection-rules.md)
covers the three other candidates we looked at:

| | **Main** | Smallest c | Twist-optimal, any b | Lean-certified |
|---|---:|---:|---:|---:|
| Field prime p | 2³⁸⁴ − 225,114,369 | 2³⁸⁴ − 464,289 | 2³⁸⁴ − 3,474,933 | 2³⁸⁴ − 2¹⁹² − 7,036,553 |
| b | 7 | 7 | 11 | 7 |
| Quadratic twist order | 3 × P383 | 9 × P381 | 3 × P383 | 160,329 × P367 |
| Group order proven in Lean | yes | no | no | yes |
| GLV split bound proven in Lean | yes | yes | yes | no |
| Field and scalar limb arithmetic proven in Lean, for a model extracted from the Go reference | yes | no | no | no |

## Does it keep GLV and the libsecp256k1 tricks?

Yes. `p ≡ 1 (mod 3)`, so `(x, y) → (βx, y)` is multiplication by `λ`, and
every scalar splits into two halves below 2¹⁹² (proven in Lean, including
for the reciprocal rounding the code uses). `p ≡ 3 (mod 4)` makes a square root one exponentiation. The
fold constant has 28 bits, so reduction modulo `p` is a one-word multiply.
`a = 0` gives the 2M + 5S doubling. Mixed addition, wNAF, Strauss
interleaving, the shared-z table and precomputed generator tables don't depend
on the prime at all.
[Which libsecp256k1 techniques carry over](docs/wiki/concepts/libsecp256k1-techniques.md)
goes through each one, what it needs, and whether this repo implements it.

## Key and signature sizes

The Schnorr scheme is BIP340 moved to this curve, with SHA-384 in place of
SHA-256. Every field element and scalar takes 48 bytes, so each object is one
and a half times the size of its secp256k1 counterpart:

| Object | secp384k1 | BIP340 on secp256k1 |
|---|---:|---:|
| Private key | 48 bytes | 32 bytes |
| Public key (x-only) | 48 bytes | 32 bytes |
| Signature (R.x followed by s) | 96 bytes | 64 bytes |

The [Schnorr page](docs/wiki/implementation/schnorr.md) has the details.

## Layout

  * The root crate `secp384k1` is the optimized implementation: six saturated
    64-bit limbs, Jacobian coordinates, GLV, Strauss multiplication, safegcd
    inversion, SHA-384, and BIP340-style Schnorr signatures. It has no
    dependencies. See the [Rust port page](docs/wiki/implementation/rust-port.md)
    for how it differs from the Go original.
  * `curvesearch/` and `cmd/k384` are the research tools, on a small
    big-integer type that stands in for Go's `math/big`: the prime search,
    parameter derivation, a verifier for every published constant, and a
    generator for the Lean GLV proofs.
  * `reference-go/` is the original Go implementation, unchanged. It is the
    oracle for the cross-language test vectors in `tests/vectors/`, and it
    still owns `limbmodel`, the tool that extracts the Lean model of the
    limb arithmetic from Go source. Delete the directory if you only want
    the Rust.
  * `lean/` holds Lean 4 proofs: that the main curve has exactly `n` points
    with `p` and `n` prime, that its embedding degree is `n − 1`, that the
    GLV split stays below 2¹⁹², that the extracted field and scalar limb code
    returns the right residues ([limb proofs](docs/wiki/verification/limb-proofs.md)),
    a full group-order proof for the first candidate, and field-reduction +
    GLV proofs for the other two. The limb proofs are about the model
    extracted from the Go, not from the Rust.
  * `docs/` is the knowledge base. Start with the
    [overview](docs/wiki/overview.md). [docs/index.md](docs/index.md) lists every
    page, `docs/wiki/` holds the pages, `docs/raw/` holds the sources they
    were built from. `SECURITY.md` and
    `CONTRIBUTING.md` document security status and the required review workflow.
  * `.github/workflows/ci.yml` runs the Rust and Go validation suites on pushes
    and pull requests. `scripts/check.sh` runs the same local checks and adds a
    PARI/GP check when `gp` is installed.

## Using it

```rust
use secp384k1::{PrivateKey, PublicKey};

let key = PrivateKey::from_bytes(&secret_48_bytes)?;   // checks 1 <= d < n
let sig = key.sign(b"message", Some(&fresh_48_random_bytes))?;

let pk = PublicKey::from_bytes(&key.public_key().to_bytes())?;
assert!(pk.verify(b"message", &sig));
```

A `PrivateKey` is not `Clone`, prints no key material, and best-effort wipes
its scalar when dropped. A `PublicKey` can only be built from an x-coordinate
that lifts to a valid curve point. `sign_verified` re-checks the signature
before releasing it, which can detect some computation faults but is not a
general fault-attack defense. Signing without `aux` is deterministic and gives
byte-identical output to the Go reference. When using `Some(aux)`, callers must
supply 48 bytes from a suitable cryptographic random-number generator. The
crate intentionally does not provide an RNG or claim that its memory-clearing
routine guarantees complete erasure.

## Speed

Measured here, on one machine, with both implementations side by side.
The machine is an Intel Xeon at 2.1 GHz with two vCPUs, shared with other
jobs, so read the ratios and not the absolute times. Rust 1.97 with
`lto = "fat"`, Go 1.24. Pure Rust and pure Go, no assembly in either.

| Operation | Rust | Go |
|---|---:|---:|
| Field multiplication | 26.4 ns | 38.9 ns |
| `scalar_mult`, k·P with GLV | 83.9 µs | 83.0 µs |
| k·P, same code without GLV | 142.2 µs | not run |
| `double_scalar_mult`, a·P + b·G | 106.7 µs | 111.5 µs |
| Schnorr verify | 112.3 µs | 118.7 µs |
| Schnorr sign (fixed-sequence path; timing not audited) | 51.1 µs | 67.9 µs |

The Go column of the [benchmarks page](docs/wiki/implementation/benchmarks.md)
(Apple M4 Max, with the NIST P-384 baseline) is still the Go measurement and
is not comparable with the table above. `cargo bench` runs the Rust ones.

## Reproducing

For the normal Rust and Go checks, run `scripts/check.sh` from a Unix-like
shell or `pwsh -File scripts/check.ps1` on Windows. These scripts check
formatting, run both test suites, run Clippy and `go vet`, independently
re-check the Rust/Lean main-curve constants with `scripts/audit_parameters.py`,
and re-derive the published curve parameters. PARI/GP is included when `gp`
is installed. Lean proofs are also built when `lake` is installed; GitHub CI
runs the pinned Lean proof build and axiom audit separately.

The individual commands are:

```sh
# Tests, with overflow checks on so a broken carry bound panics.
# Includes replaying the Go reference's vectors byte for byte.
cargo test --workspace

# Check the published group orders, twists and GLV constants.
cargo run --release -p k384 -- verify

# Full parameters for one candidate.
cargo run --release -p k384 -- params -c 225114369 -b 7

# Re-run part of the search.
cargo run --release -p k384 -- search -to 1000000

# Benchmarks.
cargo bench

# Regenerate the cross-language vectors from the Go reference.
(cd reference-go && go run ./cmd/genvectors > ../tests/vectors/go_reference.txt)

# Regenerate the Lean model of the limb code. This is Go-only: the extractor
# reads Go source.
(cd reference-go && go run ./cmd/k384 limbs > ../lean/K384/Limbs/Gen.lean)

# Lean proofs. The first command fetches prebuilt mathlib files.
cd lean
lake exe cache get Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point Mathlib.NumberTheory.LucasPrimality Mathlib.Tactic.ReduceModChar Mathlib.Tactic.NormNum.Prime Mathlib.Tactic.LinearCombination Mathlib.Tactic.Linarith Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic Mathlib.NumberTheory.LegendreSymbol.ZModChar Mathlib.Tactic
lake build
lake env lean Audit.lean
cd ..

# PARI/GP cross-check of every curve's primes, orders and GLV constants.
gp -fq verify.gp
```

[Verification status](docs/wiki/verification/status.md) says which claim is
checked by which tool and what was actually run. What's missing is on the
[open questions](docs/wiki/open-questions.md) page.

## Sources

- [SEC 2 curve parameters](https://www.secg.org/sec2-v2.pdf)
- [libsecp256k1 implementation overview](https://github.com/bitcoin-core/secp256k1#implementation-details), [scalar split and error bounds](https://github.com/bitcoin-core/secp256k1/blob/master/src/scalar_impl.h), [joint multiplication](https://github.com/bitcoin-core/secp256k1/blob/master/src/ecmult_impl.h), [fixed-generator multiplication](https://github.com/bitcoin-core/secp256k1/blob/master/src/ecmult_gen_impl.h)
- [BIP340 point decoding](https://bips.dev/340/), [SafeCurves on twists](https://safecurves.cr.yp.to/twist.html)
- The original exploration lives on the `docs/k384-curves` branch of `Roasbeef/btcd`. It's imported here as the first commit and kept verbatim in `docs/raw/`.
