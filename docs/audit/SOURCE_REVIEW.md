# Source review: curve parameters and Rust implementation

**Review date:** 2026-12-07  
**Target:** the repository as it stood on that date  
**Disposition:** useful research implementation; **not ready for production use**

This is a source-level review pass with separate arithmetic cross-checks. It
is not a signed audit by an external cryptographic firm, a proof of the Rust
program, or a claim that the curve has received independent cryptanalysis. No third party carried it out.

## Executive result

The published Rust constants for the main curve agree with the values in
`lean/K384/Main.lean`. A separate Python implementation of affine point
arithmetic confirms that the generator is on the curve, that `n*G` is the
identity, and that the published endomorphism map agrees with multiplication
by `lambda` on the generator. The GLV reciprocal constants also match their
documented rounded-division formulae. The checks are reproducible with
`scripts/audit_parameters.py`.

The arithmetic design is coherent on inspection, and the repository has
substantial tests and Lean proofs. The main assurance gap remains exactly the
one the repository documents: the Lean limb theorems are about a model
extracted from Go, while Rust-to-model agreement is tested on selected inputs.
There is no theorem in this tree whose subject is the Rust implementation.

Two Rust API issues deserve attention before wider use:

1. `AffinePoint` and `JacobianPoint` expose all coordinate and infinity fields
   publicly. Callers can bypass the checked `AffinePoint::new` constructor and
   hand off-curve or malformed projective values to public point operations.
2. `FieldVal::mul_int` is public, but its required `k <= 2^36` bound is checked
   only by `debug_assert!`. The reduction helper relies on that bound. A
   release build called outside the documented range is not guaranteed to
   return the correct field result.

Neither finding demonstrates a private-key recovery or signature forgery. They
are concrete API and assurance problems, not proof of an exploitable attack.

## Scope and method

Reviewed the source and proof layout for:

- curve parameters, generator, GLV endomorphism and reciprocal constants;
- Rust word primitives, field and scalar arithmetic, modular inversion,
  affine/Jacobian point operations, scalar multiplication and the signing API;
- the relationship between `src/tests/lean_model.rs`,
  `lean/K384/Limbs/Gen.lean`, the Lean arithmetic theorems and their Go-side
  extractor;
- the documented constant-time and zeroization boundaries.

The separate checker uses Python's unbounded integers and a separately
written affine group law. It reads the constants from the Rust source, checks
them against Lean's main-curve declarations, and recomputes the endomorphism
and GLV reciprocal identities. Its Miller-Rabin tests are only a probable-
primality screen; the exact primality claims rest on the Lean development, not
on that script.

## Findings

### RUST-01 — Point structs permit construction of unchecked points

**Severity:** Moderate (API invariant / misuse risk)  
**Locations:** `src/group.rs`, `src/ecmult.rs`, `src/msm.rs`

`AffinePoint` exposes `x`, `y` and `infinity` as public fields. The checked
`AffinePoint::new` constructor therefore does not enforce the invariant for
all values of that public type. `JacobianPoint` likewise exposes `x`, `y`, `z`
and `infinity`, so callers can construct inconsistent states such as a
non-infinity point with `z = 0`. Public multiplication and group methods accept
these values without first validating them.

This does **not** let a caller forge the crate's `PublicKey` type: its
coordinates are private and `PublicKey::from_bytes` lifts a canonical
x-coordinate. The concern is the separately exported point API and any
application code that assumes every `AffinePoint` or `JacobianPoint` is valid.

**Recommendation:** make the coordinate fields private and provide read-only
accessors; keep unchecked constructors crate-private. If external raw-point
construction is a deliberate feature, give it an explicitly unchecked name
and provide checked constructors for both affine and projective forms. Add
tests that invalid points cannot enter operations through the checked API.

### RUST-02 — `FieldVal::mul_int` does not enforce its arithmetic precondition

**Severity:** Moderate (release-mode correctness risk)  
**Location:** `src/field.rs`, `FieldVal::mul_int`

The method is public and documents that `k` must be at most `2^36`. The body
uses `debug_assert!(k <= 1 << 36)`, which disappears in release builds. Its
final `fold_carry` step relies on `(c + 1) * FIELD_C <= 2^64`; outside the
stated range that condition is not established, and `c * FIELD_C` can exceed
a machine word. A caller that ignores the documented limit may receive an
incorrect field value without a release-mode diagnostic.

**Recommendation:** if this is an internal helper, change it to `pub(crate)`.
If it is intended as public API, make the bound an always-enforced contract
(for example, return an error for an out-of-range multiplier) and document the
failure behavior. Do not replace it with a secret-dependent branch in a
constant-time path; the internal call sites use small public constants.

### ASSURANCE-01 — The Rust arithmetic is not formally proved by the Lean theorems

**Severity:** High (formal-assurance gap; not a runtime exploit)  
**Locations:** `lean/K384/Limbs/*`, `reference-go/limbmodel/`,
`src/tests/lean_model.rs`

Lean proves the 19 word-arithmetic definitions in `lean/K384/Limbs/Gen.lean`.
That model is generated from the Go reference's `field.go` and `scalar.go`.
The Rust test module interprets those Lean definitions and compares their
outputs with Rust routines on 400 deterministic random/boundary inputs per
round of each test. This is useful differential evidence. It is not an
all-input proof of Rust, and the test interpreter itself is not verified.

The current chain is:

`Go source -> Go extractor -> Gen.lean -> Lean theorems`

and, separately:

`Gen.lean evaluator --sampled differential tests--> Rust routines`.

There is no Rust AST/MIR extraction, no theorem about Rust memory and
assignment behavior, and no proof that the Rust compiler's output preserves
the source-level arithmetic theorem. The inversion routine, square root,
group law, GLV implementation, scalar-multiplication algorithms and Schnorr
code are also outside the 19 limb theorems.

**Recommendation:** follow the staged plan in
[`RUST_LEAN_TRACEABILITY.md`](RUST_LEAN_TRACEABILITY.md). Treat the current
conformance suite as regression testing, not formal verification.

### CT-01 — Constant-time behavior is empirical and target-specific

**Severity:** High residual risk for secret-bearing production use  
**Locations:** `src/ct.rs`, `src/modinv.rs`, `src/arith.rs`,
`docs/wiki/verification/constant-time-testing.md`

The signing path uses complete addition, masked table scans and a fixed-length
inverse. The barrier is `core::hint::black_box`, which is a compiler barrier
technique, not a language-level constant-time guarantee. The repository's
reported Valgrind and timing results were obtained on one x86-64 Linux setup.
The memcheck result also documents the intentional zero-nonce check in
`sign_with`. Other compiler versions, optimization settings, architectures,
virtualization environments and physical power/EM behavior remain open.

**Recommendation:** run the existing memcheck and timing workflows for every
supported target and release compiler. Inspect the generated assembly for
secret-dependent branches and addresses. Keep the existing documentation's
careful wording; do not call this implementation formally constant-time.

### MEM-01 — Secret erasure remains best-effort

**Severity:** Moderate residual risk  
**Locations:** `src/scalar.rs`, `src/zeroize.rs`, `src/schnorr.rs`, `src/ct.rs`

`PrivateKey` and `Blinding` wipe their owned secret fields on drop, and
selected temporary buffers are explicitly wiped. However, `Scalar` is
`Copy`, and Rust/LLVM may create register, stack or temporary copies that are
not covered by the explicit writes. The repository's warning that wiping is
best-effort is accurate.

**Recommendation:** keep the warning. For a production design, review whether
secret-bearing scalar values need to be `Copy`, reduce copies at API
boundaries, and assess a maintained zeroization implementation and the
compiler output for each release target.

### CURVE-02 — The twist cofactor's large factor is not Lean-proved prime

**Severity:** Moderate (mathematical assurance gap)  
**Location:** `lean/K384/Main.lean`, `docs/wiki/verification/status.md`

Lean proves that the quadratic twist has exactly `3*m` points. The main Lean
development does not prove that `m` is prime. The repository's status matrix
records a probabilistic Go check and a PARI/GP `isprime` result for that claim;
the PARI/GP check was not available in this review environment. The Python
checker added here verifies the order identity `2p + 2 = n + 3m`, not the
primality of `m`.

This does not invalidate the Lean theorem for the twist's cardinality. It
means the stronger phrase “twist order is three times a 383-bit prime” must be
supported by the separate PARI/GP result or a Lean primality certificate for
`m`, not by `K384.Main.twist_group_order` alone.

**Recommendation:** add a machine-checkable primality certificate for `m` to
Lean (or retain and reproducibly run the PARI/GP proof as a separately named
result). Keep the order theorem and the factor-primality claim separate.

### CURVE-01 — Novel curve and Schnorr construction lack outside cryptanalysis

**Severity:** High residual risk for production use  
**Locations:** `README.md`, `SECURITY.md`, `src/schnorr.rs`, `lean/K384/Main.lean`

The Lean development establishes the stated field/group properties and the
parameter checker reproduces key algebraic identities. Those facts do not
constitute a security proof for a new curve-selection rule or for the
project-specific Schnorr protocol. The signature format is BIP340-inspired,
not BIP340, and it has no external standard or independent interoperability
vectors. The generator, curve, twist, endomorphism and protocol have not been
reviewed by an external cryptographer in this repository's history.

**Recommendation:** retain the research-only warning. Before any production
proposal, commission independent curve cryptanalysis and protocol review,
including the twist, subgroup, endomorphism, nonce derivation, batch
verification coefficients and fault model.

### DOC-01 — Review notes contain stale implementation claims

**Severity:** Low (documentation accuracy)  
**Location:** `REVIEW_NOTES.md` (since removed)

The file says scalar blinding, randomized projective coordinates, batch
verification and Pippenger multiplication are not implemented. They are
present in the current source (`src/ct.rs`, `src/schnorr.rs`, `src/msm.rs`).
The historical note was not updated after those features were added.

**Recommendation:** replace the stale statement with the current feature list
and retain the narrower caveats: signing without `sign_blinded` is not blinded,
the scalar arithmetic that forms `s` is not blinded, and the features have not
received an external cryptographic audit.

## Positive evidence

The following are supported by the source or the checks run for this review:

- `p`, `n` and `Gy` in Rust match `K384.Main.p`, `K384.Main.n` and
  `K384.Main.gy`.
- The field modulus and group order have 384 bits; `p` has the documented
  congruences; the generator satisfies `y^2 = x^3 + 7`.
- A separately implemented affine multiplication computes `n*G = infinity`.
  Combined with the Lean proof that `n` is prime and `G` is nonzero, the Lean
  theorem proves the generator has order `n`.
- `beta` and `lambda` are nontrivial cube roots of unity in their respective
  moduli, and `[lambda]G` agrees with `(beta*Gx, Gy)`.
- The reciprocal constants `ENDO_G1` and `ENDO_G2` match their documented
  nearest-integer formulae.
- `go test ./...`, `go vet ./...` and `go run ./cmd/k384 verify` passed in the
  reference-Go directory on 2026-12-07.

Run the standalone arithmetic cross-check from the repository root:

```sh
python3 scripts/audit_parameters.py
```

It has no third-party Python dependencies. Its output explicitly labels its
Miller-Rabin checks as non-proofs.

## Checks not run in this review environment

Rust/Cargo, Lean/Lake and PARI/GP were not installed in the environment used
for this pass. Consequently, this review did **not** run `cargo test`,
`cargo clippy`, `lake build`, `lake env lean Audit.lean`, or `gp -fq verify.gp`.
The Lean proof sources were inspected but not rebuilt here. Previously
recorded test results in the repository are not represented as fresh runs in
this review.

## Overall disposition

The curve's algebraic claims have meaningful formal support, and the Go and
Rust arithmetic are connected by a useful conformance test. The formal link to
Rust is not complete, the Rust API exposes unchecked points, and two critical
security domains—external cryptanalysis of the custom curve/protocol and
cross-target side-channel assurance—remain open. Keep this repository in
research-only status.
