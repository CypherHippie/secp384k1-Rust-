# Running the project

This guide takes you from a fresh computer to passing tests. This is research
code: never use it with real keys or funds.

Run every command from the project folder (the one containing `Cargo.toml`)
unless a step says otherwise.

## 1. Get the code

Unzip the archive and open a terminal in the `secp384k1-main` folder. Or clone:

```sh
git clone https://github.com/CypherHippie/secp384k1-.git
cd secp384k1-
```

The GitHub repository uses SHA-256 object names. If `git clone` fails, update
Git to a recent version, or download the ZIP from the GitHub page.

## 2. Install the tools

You need Rust, Go 1.22 or newer, and Python 3.

**Ubuntu or Debian**

```sh
sudo apt update
sudo apt install -y build-essential curl git python3 valgrind
curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh
```

Install Go from <https://go.dev/dl/>. The version packaged by your system may
be too old.

**macOS**

```sh
xcode-select --install
curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh
```

Install Go from <https://go.dev/dl/>, and Python 3 from
<https://www.python.org/downloads/> if `python3 --version` fails.

**Windows**

Install Rust with `rustup-init.exe` from <https://rustup.rs> (accept the Visual
Studio build tools it asks for), Go from <https://go.dev/dl/>, and Python from
<https://www.python.org/downloads/> (tick "Add python.exe to PATH").

Close and reopen the terminal, then check:

```sh
cargo --version
go version
python3 --version    # on Windows: python --version
```

## 3. Try it

```sh
cargo run --release --example sign_verify -- "hello world"
```

The output ends with:

```text
verifies:   true
verifies for a different message: false
```

The source is `examples/sign_verify.rs`.

## 4. Run all the checks

Linux and macOS:

```sh
sh scripts/check.sh
```

Windows (PowerShell):

```powershell
powershell -ExecutionPolicy Bypass -File scripts\check.ps1
```

Success ends with `All available checks passed.` Lean and PARI/GP are skipped
if they are not installed.

## 5. Explore the curve parameters

```sh
cargo run --release -p k384 -- verify
cargo run --release -p k384 -- params -c 225114369 -b 7
cargo run --release -p k384 -- search -to 1000000
cargo bench
```

## 6. Side-channel tests

Memory-access and branch test (Linux with Valgrind):

```sh
sh scripts/ct-memcheck.sh
```

Success ends with `memcheck: all expectations met`.

Compiled-code regression check (Linux, needs `objdump`; a baseline is included
for x86-64 only):

```sh
sh scripts/ct-asm-guard.sh
```

Timing test (any system). Close other programs first, because noise affects it:

```sh
cargo run --release -p ctcheck -- timing --samples 100000
```

The rows named `leaky_...` are controls and must report a leak. Every other row
should say `no leak seen`. A clean run does not prove the code is safe.

## 7. Lean proofs (optional, large download)

Install elan, the Lean version manager:

```sh
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
```

On Windows, follow <https://lean-lang.org/install/>. Then:

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

`lake exe cache get` downloads compiled mathlib files. Without it, mathlib is
built from source, which takes hours. In the audit output, the only axioms
listed should be `propext`, `Classical.choice` and `Quot.sound`.

## 8. PARI/GP (optional)

Install PARI/GP from <https://pari.math.u-bordeaux.fr/download.html>, then:

```sh
gp -fq verify.gp
```

## When something fails

| Message | What to do |
|---|---|
| `cargo: command not found` | Reopen the terminal so the new PATH loads. |
| `required tool not found: go` | Install Go (step 2) and reopen the terminal. |
| `linker 'cc' not found` | Install `build-essential` (Linux) or the Xcode tools (macOS). |
| `valgrind not found` | Install Valgrind, or skip step 6's first test. |

For anything else, open an issue with the command, the full output, your
operating system and the output of `cargo --version`. Report suspected security
problems as described in [SECURITY.md](SECURITY.md).
