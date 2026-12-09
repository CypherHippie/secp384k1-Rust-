# Rust-to-Lean traceability and formalization plan

## Current state: tests connect the code; proofs do not yet cover Rust

The repository has a real Lean arithmetic development and a useful Rust
conformance test. Those two things should not be conflated.

### What Lean currently proves

`lean/K384/Limbs/Gen.lean` defines 19 straight-line word programs. The Lean
theorems in `lean/K384/Limbs/Mul.lean`, `Sqr.lean`, `Field.lean` and
`Scalar.lean` prove the specified arithmetic properties of those definitions.
For the main curve, the theorems include the six-by-six-limb product and
square, field reduction and field operations, the scalar complement fold,
wide scalar reduction, and modular scalar operations.

The curve-level development in `lean/K384/Main.lean` separately proves the
main field and group-order claims, the generator order, cofactor one and twist
order. It also proves the stated embedding degree. These are mathematical
theorems about the constants and the Lean point model; they are not theorems
about Rust functions.

### What connects Rust to those definitions today

`src/tests/lean_model.rs` includes `Gen.lean` as text, parses its straight-line
`def` bodies, evaluates the primitives with integer semantics corresponding
to `K384.Limbs.Prim`, and compares the resulting words to the Rust functions.
The test names and map are:

| Rust source | Rust function | Lean definition | Lean theorem |
|---|---|---|---|
| `src/field.rs` | `mul6` | `Gen.mul6` | `mul6_spec` |
| `src/field.rs` | `sqr6` | `Gen.sqr6` | `sqr6_spec` |
| `src/field.rs` | `reduce` | `Gen.reduce` | `reduce_spec` |
| `src/field.rs` | `fold_carry` | `Gen.foldCarry` | `foldCarry_spec` |
| `src/field.rs` | field multiply | `Gen.fieldMul` | `fieldMul_spec` |
| `src/field.rs` | field square | `Gen.fieldSqr` | `fieldSqr_spec` |
| `src/field.rs` | field add | `Gen.fieldAdd` | `fieldAdd_spec` |
| `src/field.rs` | field subtract | `Gen.fieldSub` | `fieldSub_spec` |
| `src/field.rs` | field negate | `Gen.fieldNeg` | `fieldNeg_spec` |
| `src/field.rs` | `mul_int` | `Gen.fieldMulInt` | `fieldMulInt_spec` |
| `src/field.rs` | `normalize` | `Gen.fieldNormalize` | `fieldNormalize_spec` |
| `src/scalar.rs` | `add_d` | `Gen.addD` | `addD_spec` |
| `src/scalar.rs` | `reduce_once` | `Gen.scalarReduceOnce` | `scalarReduceOnce_spec` |
| `src/scalar.rs` | `reduce_wide` | `Gen.scalarReduceWide` | `scalarReduceWide_spec` |
| `src/scalar.rs` | scalar multiply | `Gen.scalarMul` | `scalarMul_spec` |
| `src/scalar.rs` | scalar square | `Gen.scalarSqr` | `scalarSqr_spec` |
| `src/scalar.rs` | scalar add | `Gen.scalarAdd` | `scalarAdd_spec` |
| `src/scalar.rs` | scalar negate | `Gen.scalarNeg` | `scalarNeg_spec` |
| `src/scalar.rs` | scalar subtract | `Gen.scalarSub` | `scalarSub_spec` |

The conformance tests use 400 deterministic random/boundary rounds in each
field/scalar test. That is regression evidence over the selected inputs. It is
not a universal proof, and the test interpreter is not verified.

### Exact boundary of the current claim

The source of `Gen.lean` is `reference-go/field.go` and
`reference-go/scalar.go`, not `src/field.rs` or `src/scalar.rs`. The Go
`limbmodel` extractor is tested against the Go implementation and against the
checked-in generated Lean model. Rust's agreement is tested separately.

Therefore, the current evidence has this form:

```text
Go limb source
    │
    ▼
Go AST-based extractor ───────► Gen.lean ───────► Lean theorem proofs
                                      │
                                      ▼
                          Rust conformance tests
                                      ▲
                                      │
                              Rust limb functions
```

The arrow from the Go-generated model to Rust is a finite test suite, not a
proof-producing translation. Neither the extractor nor the Rust test
interpreter has a formal semantics-preservation theorem. No aliasing,
non-limb Rust functions, or compiled machine code is covered by these theorems.

## Work required for a direct Rust proof

A credible source-level formal connection should be delivered in stages. Do
not simply rename the existing conformance test as a proof.

1. **Pin the complete toolchain.** Choose a Rust-to-Lean extraction route
   (for example, Charon/Aeneas), pin exact commits and compiler versions, and
   resolve compatibility with Lean 4.26.0 and the project's mathlib revision.
   Preserve a reproducible build in CI.
2. **Extract the Rust source itself.** Extract the implementations in
   `src/arith.rs`, `src/field.rs` and `src/scalar.rs`. The generated model must
   be derived from Rust source, not copied by hand from Go or reconstructed
   from the comments.
3. **Model machine-word semantics.** Explicitly cover `u64`, `u128`, casts,
   wrapping operations, carry/borrow tuples, array indexing, loops and
   mutation. Prove the correspondence of `add64`, `sub64`, `mul64` and
   `mul_add` to the Lean word primitives under their stated preconditions.
4. **Prove each extracted function.** Show the extracted Rust definitions
   satisfy the same field/scalar statements as the existing Lean theorems.
   Use the preconditions in the Rust code as theorem hypotheses and check that
   every internal call site discharges them.
5. **Close the source-to-object boundary honestly.** State what the extraction
   proves about Rust source semantics and what remains trusted in the Rust
   compiler, LLVM, linker, target architecture and FFI/runtime, if any. A
   source proof alone is not a machine-code constant-time proof.
6. **Extend beyond limbs only after the core is stable.** Modular inversion,
   square root, point formulas, GLV recoding, scalar multiplication, batch
   verification and Schnorr require additional models and theorems. They are
   not implied by proving the limb primitives.
7. **Keep differential tests.** Retain the current Lean-model comparisons and
   big-integer/vector tests as independent regression layers even after
   extraction-based theorems exist.

## Acceptance criteria for calling the link formal

Do not mark the Rust-to-Lean connection complete until all of the following
are checked in and run in CI:

- the Lean source is generated from the current Rust source by a pinned,
  reproducible extractor;
- changes to the relevant Rust functions necessarily change the extracted
  artifact or fail the generation check;
- Lean proves the extracted function bodies against the field/scalar specs;
- the primitive semantics, loop bounds and memory/aliasing model are explicit;
- the Lean kernel build and Rust tests both pass on every protected change;
- the documentation names the trusted computing base and the proof's exact
  scope.

Until then, the precise statement is: **Lean proves the arithmetic model;
Rust is tested against that model on sampled inputs. The Rust implementation
is not formally verified.**
