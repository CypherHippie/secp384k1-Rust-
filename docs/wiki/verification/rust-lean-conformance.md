---
title: Rust to Lean conformance
type: verification
updated: 2026-12-07
sources: [src/tests/lean_model.rs, lean/K384/Limbs/Gen.lean, lean/K384/Limbs/Prim.lean, docs/wiki/verification/limb-proofs.md]
---

# Rust to Lean conformance

The [limb proofs](limb-proofs.md) are about `Gen.lean`, a model extracted from
the Go reference. The Rust crate runs the same algorithm but nothing tied it to
that model. `src/tests/lean_model.rs` does so by testing: it parses `Gen.lean`
at build time, evaluates each of the 19 definitions with the exact semantics
of `Limbs/Prim.lean`, and compares every output word with the Rust function of
the same name (`mul6`, `sqr6`, `fold_carry`, `reduce`, the field operations,
`add_d`, `reduce_once`, `reduce_wide` and the scalar operations) on 400 random
and boundary inputs each, within each theorem's stated preconditions. A
mutation that changes the field subtraction makes it fail.

## What this is not

It is not a proof about the Rust. It shows agreement on the inputs tried, and
says nothing about aliasing, about code outside the model (inversion, square
root, group law, the Schnorr code), or about the compiled binary. The
interpreter is about 100 lines of test code that nobody has audited. The more
detailed source-to-theorem map and acceptance criteria are in
[`docs/audit/RUST_LEAN_TRACEABILITY.md`](../../audit/RUST_LEAN_TRACEABILITY.md).

## What a real connection needs

Not done. The route
is to extract the Rust to Lean with Charon and Aeneas, which model Rust's
ownership and so remove the aliasing caveat, and then prove that each
extracted function returns the words of the arithmetic statement in
`Limbs/Field.lean` and `Limbs/Scalar.lean`. The arithmetic lemmas would carry
over. The Aeneas toolchain must be made to build next to this project's Lean
4.26.0 and mathlib pins. That is a project of its own. The group law and
Schnorr code would need loops, data-dependent control flow and a model of
`unsafe`-free memory, as the [Goose trial](limb-proofs.md) noted for Go.
