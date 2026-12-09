# Review of the limb implementation, 2026-12-05

This is a condensed record of a single internal, adversarial, report-only
review pass. It was not an external audit. It reviewed
commit `3494104`, when the implementation still targeted
`p = 2^384 - 464289`. The port to `p = 2^384 - 225114369` came afterwards and
was not part of this review.

## Verdict

No correctness bug found. Every bound derived by hand held, and scratch tests
(about 2 million structured inputs plus 8,856 `DoubleScalarMult` edge
combinations) all agreed with `math/big`.

## Findings

F1. The reciprocal split bound is provable at 2^192, while the code, the test
and the README treated it as unproven or as 2^193. The multiplier is within
1/2 of `2^576*By/n` and `k < 2^384`, so `k*g/2^576` is within `2^-193` of the
exact quotient. Hence `u` and `v` are within `1/2 + 2^-193` of exact, and
`|k_i| <= (1/2 + 2^-193)(|A_i| + |B_i|)`, where `(|A_i| + |B_i|)/2` is about
`0.79 * 2^192`. Checked on 1,304,000 scalars, 1 million of them built to sit
on rounding boundaries: `u` differed from exact rounding 3,300 times and `v`
13,190 times, always by exactly 1, and the worst half had 192 bits.

F2. The README said `k384 verify` checks every published constant, but it
pinned only the 464289 curve and the Lean-certified curve.

F3. The README said any `n > p` overshoots 2^384. That is generic, not a
theorem: `p < n < 2^384` needs `0 <= -t < c - 1`, which nothing forbids but
which is very unlikely with traces around 2^192. No scan row has it.

F4. "Worst-case half is at most sqrt(n) < 2^192 for every one of these
curves" is half right. The `sqrt(n)` part holds: the short vectors are
`±(a,b)`, `±(-b,a-b)`, `±(b-a,-a)` with `a^2 - ab + b^2 = n`, and for any two
the coordinate sum is at most `2*sqrt(n)`. The `< 2^192` part only holds when
`n < 2^384`.

F5. `MulInt`'s documented limit on `k` was conservative and unenforced.
Callers pass only 3, 4 and 8.

F6. The "CM + order-n point" argument for the group order is correct, but it
needs only Hasse's bound. The CM orders are an extra consistency check.

Unreachable: `Double` skipping `y = 0`, and the claim that every table
addition in `oddMultiplesGlobalZ` is generic, both assume the input point is
on the curve. An off-curve point of small order would give garbage silently.

## Checked and found correct

Field: `mulAdd` cannot overflow, `reduce` and `foldCarry` bounds, `Add` with
a double carry, the `Sub` double-borrow path, `Normalize`, `sqr6` (matched
`mul6` bit for bit), the addition-chain exponents, `LiftX`.

Scalar: `reduceWide` round bounds, tested over all 4,096 patterns of
all-zero and all-one limbs, 500k structured inputs and 20k values within 3 of
a multiple of `n`. `reduceOnce`, `Add`, `Negate(0)`, `IsHigh`.

Group and multiplication: `Double` aliasing, `addAffineScaled` including its
infinity branch, the `zr` bookkeeping and rescale in `oddMultiplesGlobalZ`,
`wnaf` for widths 2 to 15 including the unreduced all-ones scalar,
`mulShift576` output width, the `ScalarBaseMult` table, and
`DoubleScalarMult` over points `±G`, `±2G`, `3G`, `5G`, `15G`, `±4095G`,
`λG`, `λ²G`, `−λG`, `16G`, `((n−1)/2)G` with scalars 0, tiny values, `n−1`,
`n−2`, `λ`, `λ²`, the half-order boundary, `2^192`, `2^383`, including cases
where the result is infinity and nil, zero or infinite inputs.

README: the twist-cofactor proof, the 2M+5S and 7M+4S counts, and every
data-backed claim (4,278 rows, twist part 3 appearing 404 times, the first
hits at 464,289, 42,367,239 and 225,114,369, the SECG rows).
