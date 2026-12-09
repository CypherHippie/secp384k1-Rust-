---
title: Schnorr signatures
type: implementation
updated: 2026-12-06
sources: [reference-go/schnorr.go, reference-go/schnorr_test.go]
---

> **Rust port.** This page was written against the Go implementation, now in
> `reference-go/`. The Rust crate runs the same algorithm, so the description
> holds. Function names are Go's (`mulAdd`, `scalarBaseMultCT`) and are
> `snake_case` in Rust. What changed is on the [Rust port page](rust-port.md).

# Schnorr signatures

`schnorr.go` is BIP340 moved to the 384-bit curve. It is not a standard, and
it has no test vectors outside this repo.

## What stays and what changes

The structure is BIP340's: x-only public keys, an implicit even `y` for both
the public key and the nonce point, a challenge that commits to the public
key, and a nonce derived from the key, the message and optional auxiliary
randomness.

| | BIP340 | Here |
|---|---|---|
| Public key | 32 bytes | 48 bytes |
| Signature | 64 bytes | 96 bytes |
| Hash | SHA-256 | SHA-384 |
| Tags | `BIP0340/aux`, `/nonce`, `/challenge` | `secp384k1/aux`, `/nonce`, `/challenge` |
| Message | 32 bytes in the original text | any length |

SHA-384's 48-byte output matches the scalar size, as SHA-256's does for
secp256k1. A hash value is below 2³⁸⁴ and `n` is above 2³⁸³, so reducing it
modulo `n` is a single conditional subtraction. The tags are the scheme's
own so that its hashes can't collide with BIP340's.

One difference in shape: BIP340's tagged hash prefix, two SHA-256 outputs,
fills exactly one 64-byte block, so the midstate can be cached. Two SHA-384
outputs are 96 bytes and a SHA-384 block is 128, so that trick doesn't
carry over as is.

## API

`NewPrivateKey` takes 48 bytes in `[1, n − 1]`, computes the public point on
the [constant-time path](constant-time.md), and stores the scalar negated if
needed so that it belongs to the even-`y` point.

`ParsePublicKey` lifts a 48-byte x-coordinate once and keeps the point. A
`PublicKey` used for many verifications pays for the square root one time.

`Sign(msg, aux)` returns 96 bytes: the nonce point's x-coordinate, then
`s = k + e·d mod n`. With `aux` nil the signature is deterministic. `Sign`
doesn't verify its own output, which BIP340 recommends as a defence against
faults. A caller that wants that can call `Verify`.

`Verify(msg, sig)` rejects `r ≥ p` and `s ≥ n`, computes
`R = s·G − e·P` with [DoubleScalarMult](point-multiplication.md), and
accepts when `R` is finite, has x-coordinate `r`, and has an even `y`. It
compares x in Jacobian form first (`X = r·Z²`), so a wrong signature is
usually rejected before the one inversion the parity check needs.

## One unreachable case

If the nonce hash reduces to zero modulo `n`, signing can't continue. BIP340
fails there too. The probability is about 2⁻³⁸³, so `Sign` panics instead of
returning an error that no caller could ever see.

## How it's tested

`TestSchnorr` signs and verifies under 200 random keys, with and without
auxiliary randomness. It checks that the public key equals `d·G` according
to the `math/big` oracle, that keys round-trip through their bytes, that
deterministic signing repeats, and that a flipped bit in the signature, a
changed message and a different key are all rejected. It also builds the
signature whose nonce point is the negation of the real one, which has the
right x and an odd `y`, and checks that it's rejected.
`TestSchnorrEncoding` covers the range checks on keys and signatures.
`TestSchnorrZeroKey` checks that a `PublicKey` nobody initialized rejects
everything, a case the [second review](../sources/second-review.md) found
was accepting everything.

Nothing outside this repo has checked the scheme, and the tests can't show
that it interoperates with anything, because there's nothing to interoperate
with.
