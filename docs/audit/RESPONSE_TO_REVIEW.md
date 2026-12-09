# Response to the 2026-12-07 source review

This records what was done about each finding, and what is still open. Nothing
here upgrades the project beyond research-only status.

| Finding | Status | What changed or what remains |
|---|---|---|
| RUST-01 point fields public | Fixed | `AffinePoint` and `JacobianPoint` fields are `pub(crate)`. Outside code builds points with `AffinePoint::new` (checked), `lift_x`, `from_affine` or the group operations, and reads them with `x()`, `y()` and `is_infinity()`. Test: `checked_constructors_reject_bad_points`. |
| RUST-02 `mul_int` bound | Fixed | `mul_int` is `pub(crate)` and its bound is an `assert!` that also runs in release builds. Every call site passes a public constant, so there is no secret-dependent branch. Test: `mul_int_rejects_large_multiplier`. |
| DOC-01 stale notes | Fixed | The stale notes file was updated and has since been removed. |
| ASSURANCE-01 no proof about Rust | Open | See below. |
| CT-01 constant time is empirical | Open | Tested on x86-64 virtual machines only. `.github/workflows/ct.yml` covers other targets; no passing run is recorded yet. |
| MEM-01 wiping best-effort | Open | Unchanged. |
| CURVE-02 twist factor primality | Open | Lean proves the twist has `3*m` points. That `m` is prime rests on `verify.gp` (PARI/GP). No Lean certificate was written. |
| CURVE-01 no outside cryptanalysis | Open | Needs people, not code. |

## The Lean situation

The Lean project was built from source on 2026-12-07 and the axiom audit run.
Both passed. See [verification status](../wiki/verification/status.md).

The conformance test (`src/tests/lean_model.rs`) passes. It remains sampled
testing. The proof that would count, extracting `src/field.rs` and
`src/scalar.rs` with Charon and Aeneas and proving them against the existing
specs, is laid out in `RUST_LEAN_TRACEABILITY.md` and has not been done.
Charon needs a nightly Rust toolchain with `rustc-dev`. The head of Aeneas
pinned Lean and mathlib v4.36.0 when checked, while `lean/` is on v4.26.0, so a
matching older Aeneas commit or an upgrade of `lean/` is needed.

## Later fixes

`cargo fmt --check` was failing and is fixed. Memcheck under other build
profiles found secret-dependent comparisons in the two `from_bytes_reduced`
functions, now fixed, and the timing harness was biased and is fixed. See
[constant-time testing](../wiki/verification/constant-time-testing.md).

## Next steps that need other people or machines

1. Get passing runs of the CI workflow and `ct.yml` on GitHub, for aarch64, macOS and Windows.
2. Do the Aeneas extraction and proofs with a pinned Charon toolchain.
3. Add a Lean or PARI primality certificate for the twist's large factor.
4. Commission external cryptanalysis of the curve and Schnorr scheme.
