# Contributing

Thanks for taking an interest in the project. Changes to cryptographic code
need unusually strong evidence. A passing unit test is necessary, but it is
not sufficient to establish security.

## Before changing code

Read [`SECURITY.md`](SECURITY.md), [`RUNNING.md`](RUNNING.md), the relevant
implementation page under [`docs/wiki/implementation/`](docs/wiki/implementation/),
and the corresponding Rust and Go code. Keep mathematical claims separate
from implementation claims. Do not describe the custom curve or Schnorr
scheme as standardized or production-ready.

## Required checks

For Rust changes, run from the repository root:

```sh
cargo fmt --all -- --check
cargo test --workspace
cargo clippy --workspace --all-targets
cargo run --release -p k384 -- verify
```

For changes that touch the Go reference or its shared algorithms, also run:

```sh
cd reference-go
go test ./...
go vet ./...
go run ./cmd/k384 verify
```

The convenience script `scripts/check.sh` runs the normal Rust and Go checks.
PARI/GP and Lean checks are additional mathematical cross-checks; see the
README and `lean/README.md` for their prerequisites and commands.

## Arithmetic changes

Every new arithmetic routine in the Rust implementation must be tested
against the independent `curvesearch::bigint` oracle, including edge cases,
maximum-width operands, zero, and values around the modulus. Keep overflow
checks enabled in tests. If a routine is also implemented by the Go reference,
add or update cross-language vectors in `tests/vectors/go_reference.txt` and
regenerate them with:

```sh
cd reference-go
go run ./cmd/genvectors > ../tests/vectors/go_reference.txt
```

Do not weaken input canonicality checks or replace constant-time-oriented
operations with data-dependent branches or indexing. Any change to code that
handles secrets must document its timing assumptions and memory-clearing
limits. The crate's `unsafe_code` policy and the single documented unsafe
clearing module should remain unchanged unless a specific, reviewed reason is
recorded.

## Documentation

When an implementation or verification claim changes, update the affected
pages under `docs/wiki/` and [`docs/index.md`](docs/index.md) in the same
commit. Raw research material under `docs/raw/` is kept as a record.

Every wiki page starts with a short header giving its `title`, `type`,
`updated` date and `sources`. Pages link to each other with relative links,
and `docs/index.md` lists all of them. Keep a page to one subject.

Copy numbers and constants from tool output. Say how each claim is known:
proven in Lean, checked by `k384`, tested, measured, or argued in prose. If
something was not run, say so.

## Code style

Comments are complete sentences. Constants come from
`cargo run -p k384 -- params`. The root crate has no dependencies and one
`unsafe` block, in `src/zeroize.rs`. The signing path has been tested for
leaks on x86-64 virtual machines only, and no page or comment should suggest
more than that.

## Pull requests

Describe the change, its security implications, the tests actually run, the
toolchain and target architecture, and any checks that could not be run. Do
not report a check as passing unless it was executed successfully.
