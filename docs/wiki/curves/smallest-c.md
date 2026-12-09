---
title: Smallest-c curve (c = 464,289)
type: curve
updated: 2026-12-05
sources: [reference-go/cmd/k384/main.go, docs/raw/data]
---

# Smallest-c curve (c = 464,289)

`y² = x³ + 7` over `p = 2³⁸⁴ − 464,289`. This was the preferred candidate in
the [original write-up](../sources/original-writeup.md), and the first target
of the Go implementation.

## Parameters

The block below is the output of `go run ./cmd/k384 params -c 464289 -b 7`.
`beta` is a field element modulo `p`, `lambda` is a scalar modulo `n`, and
`A`, `B` are the reduced basis of the GLV lattice.

```text
p       = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8ea5f
p mod 4 = 3, p mod 3 = 1
b       = 7
n       = 0xffffffffffffffffffffffffffffffffffffffffffffffffb9507b9c95e5c43bdca695014908513bac3f5f316d7b5103 (384 bits, n<p: true)
2^k - n = 191 bits
Gx      = 0x1
Gy      = 0x780cf10c3a57e27b19da8946b2457d4df492b8adddb4b85bbc107f79a0a868aecaaef47fbf9ccd47978f91edfaff17f5
twist   = 9 * (381-bit remainder, prime: true)
embedding degree > 100000: true
beta    = 0x114bc6c1ab890315fab6e837fe1ec8a83f710d4d0a65dfb956f78f76e045481fc8fa88ce1d17ada6c968b2e31433f4e7
lambda  = 0x1b6be8e4d61f4a7aa9344b2feb94c649a703326b78a7d6a79548a9be408d99259c8ad2e47e3db7e2018eedfd8bb9ffc7
A       = (4455985839122158548304480817625371162995140355045618113817, -2722779631016413538474346945007139991056261296121139086270)
B       = (2722779631016413538474346945007139991056261296121139086270, 7178765470138572086778827762632511154051401651166757200087)
split halves are below 2^192 in magnitude
cycle partner: y^2 = x^3 + 2 over F_n has p points
```

## Why it's here

It's the first hit when the twist requirement is "a prime times a cofactor of
at most 9" instead of the optimum. Before it, `c = 170,937` and
`c = 308,133` pass every test except the twist one. The wider scan confirmed
it's the only `b = 7`, `p ≡ 3 (mod 4)` curve of that kind for all `c` up to
10⁸.

Its twist order is 9 × P381. That's about one bit weaker than the
[main curve](secp384k1.md)'s 3 × P383, which doesn't matter in practice. The
reason the project moved on is the rule, not the bit: the cutoff of 9 is a
judgment call, and the main curve's rule doesn't need one. See
[selection rules](../concepts/selection-rules.md).

Its advantages are a 19-bit fold constant and a 191-bit `2³⁸⁴ − n`. Neither
changes the measured cost of anything.

The curves `b = 5` and `b = 7` have the same order over this field, so they
are isomorphic. The 2-cycle partner is `y² = x³ + 2` over F_n.

`lean/K384/Preferred.lean` proves the field fold and the GLV split bound for
this curve ([Lean proofs](../verification/lean-proofs.md)). `verify.gp`
covers it with an SEA point count, which has not been re-run here.
