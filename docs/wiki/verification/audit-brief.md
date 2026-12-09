---
title: Audit brief
type: verification
updated: 2026-12-07
sources: [SECURITY.md, src/, lean/, verify.gp]
---

# Audit brief

No external, third-party cryptographic audit has been done, and nothing in this
repository can stand in for one. A bounded source-level review was recorded on
2026-12-07 in [`docs/audit/SOURCE_REVIEW.md`](../../audit/SOURCE_REVIEW.md);
it is not a specialist cryptographic audit and does not close the findings below.
This page is what an outside reviewer would need.

**Curve.** The parameters, the prime order, the embedding degree, the CM
discriminant, the endomorphism constants and the twist security are checked by
`k384 verify`, `verify.gp` and the [Lean proofs](lean-proofs.md). The selection
rule is not a standard and has no published review. Questions for a
cryptographer: security against known attacks on this size and shape of
curve, twist and subgroup properties, and whether the Schnorr variant (SHA-384,
48-byte x-only keys, its tagged hashes and nonce derivation) is sound.

**Rust.** High-risk code: `src/ct.rs` (masked lookups, blinding), `src/modinv.rs`
(safegcd, the barrier fix), `src/field.rs` and `src/scalar.rs` (carry chains
and bounds), `src/ecmult.rs` (tables, GLV split), `src/msm.rs`, `src/schnorr.rs`
(nonce derivation, batch coefficients) and the single `unsafe` block in
`src/zeroize.rs`. Run `cargo test --workspace`, `cargo run --release -p k384 --
verify`, `sh scripts/ct-memcheck.sh` and `ctcheck timing`.

**Known limits to hand over.** Constant time was tested on one machine only;
blinding has no hardware evidence; secret wiping is best-effort; the Lean
proofs are about a Go-derived model and Rust only has sampled conformance tests;
the Lean development proves the twist order `3m` but does not prove `m` prime.
The historical formatting result (129 diffs under `cargo fmt --check`) needs a
fresh Cargo run before being treated as the current state.
