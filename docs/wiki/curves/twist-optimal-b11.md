---
title: Twist-optimal curve with b = 11 (c = 3,474,933)
type: curve
updated: 2026-12-05
sources: [reference-go/cmd/k384/main.go, docs/raw/data]
---

# Twist-optimal curve with b = 11 (c = 3,474,933)

`y² = x³ + 11` over `p = 2³⁸⁴ − 3,474,933`.

## Parameters

The block below is the output of `go run ./cmd/k384 params -c 3474933 -b 11`.
`beta` is a field element modulo `p`, `lambda` is a scalar modulo `n`, and
`A`, `B` are the reduced basis of the GLV lattice.

```text
p       = 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcafa0b
p mod 4 = 3, p mod 3 = 1
b       = 11
n       = 0xffffffffffffffffffffffffffffffffffffffffffffffff543c2d2ad7e2c5dbde01406eb73896c9be6b508b0374d0d1 (384 bits, n<p: true)
2^k - n = 192 bits
Gx      = 0x2
Gy      = 0xd0594a7eed5eb0fa12555a7c12b417f413b2d0aaba08921f094f1cf020fe72993b925e8c389a0ac4ae9af7910b3ef35
twist   = 3 * (383-bit remainder, prime: true)
embedding degree > 100000: true
beta    = 0xbdcba31d08f6fd7db454777840de584a90d4765c582466b089657045158a68836035253c00793b7b152627fd85955961
lambda  = 0x58ba1cbece1eab723d3c6ebc6f0bb834e2e06fea780246e15aebe82947ffacab6909a977292332e83b36362c23836897
A       = (5519894953373286081329018189285906727620685037740158012313, -1308230982303028066324486688125457806456135551685336801888)
B       = (1308230982303028066324486688125457806456135551685336801888, 6828125935676314147653504877411364534076820589425494814201)
split halves are below 2^192 in magnitude
cycle partner: y^2 = x^3 + 10 over F_n has p points
```

## Why it's here

Keep the optimal [twist](../concepts/twist-security.md) (3 times a prime) and
`p ≡ 3 (mod 4)`, but let `b` be the smallest value that gives a prime order
instead of insisting on 7. The first hit comes at `c = 3,474,933`, about 65
times earlier than the [main curve](secp384k1.md).

The price is that the equation is no longer Bitcoin's, and the generator
moves to `x = 2` because 12 isn't a square in this field. If "smallest
constant" mattered more than "same equation", this would be the pick.

`lean/K384/TwistOptimal.lean` proves the field fold and the GLV split bound
for it ([Lean proofs](../verification/lean-proofs.md)). The 2-cycle partner
is `y² = x³ + 10` over F_n.
