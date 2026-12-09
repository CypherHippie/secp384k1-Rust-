#!/usr/bin/env python3
"""Independent, dependency-free checks of the Rust curve constants.

This script is an arithmetic cross-check, not a primality certificate and not
an implementation proof.  The Lean development remains the source of formal
proofs for p and n.  See docs/audit/SOURCE_REVIEW.md.
"""
from __future__ import annotations

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

def fail(message: str) -> None:
    raise SystemExit(f"FAIL: {message}")


def require(condition: bool, message: str) -> None:
    if not condition:
        fail(message)
    print(f"[ok] {message}")


def source(path: str) -> str:
    return (ROOT / path).read_text(encoding="utf-8")


def parse_u64_array(text: str, name: str) -> list[int]:
    match = re.search(
        rf"(?:pub(?:\([^)]*\))?\s+)?const\s+{re.escape(name)}\s*:\s*\[u64;\s*\d+\]\s*=\s*\[(.*?)\];",
        text,
        re.S,
    )
    if not match:
        fail(f"could not find {name} array")
    return [int(v.replace("_", ""), 0) for v in re.findall(r"0x[0-9a-fA-F_]+|\d[\d_]*", match.group(1))]


def parse_hex_limbs(text: str, name: str) -> int:
    start = text.find(f"const {name}")
    if start < 0:
        fail(f"could not find {name}")
    end = text.find(";\n", start)
    if end < 0:
        fail(f"could not terminate {name}")
    block = text[start:end]
    hex_text = "".join(re.findall(r'"([0-9a-fA-F]+)"', block))
    if not hex_text:
        fail(f"could not parse hexadecimal strings for {name}")
    return int(hex_text, 16)


def parse_concat_hex(text: str, name: str) -> int:
    return parse_hex_limbs(text, name)


def parse_main_hex(name: str) -> int:
    text = source("lean/K384/Main.lean")
    match = re.search(rf"def\s+{re.escape(name)}\s*:\s*(?:ℕ|F p)\s*:=\s*0x([0-9A-Fa-f]+)", text)
    if not match:
        fail(f"could not find Lean Main.{name}")
    return int(match.group(1), 16)


def inv_point(p: int, point: tuple[int, int] | None) -> tuple[int, int] | None:
    if point is None:
        return None
    return (point[0], (-point[1]) % p)


def point_add(p: int, left: tuple[int, int] | None, right: tuple[int, int] | None):
    if left is None:
        return right
    if right is None:
        return left
    x1, y1 = left
    x2, y2 = right
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if left == right:
        if y1 == 0:
            return None
        slope = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        slope = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (slope * slope - x1 - x2) % p
    y3 = (slope * (x1 - x3) - y1) % p
    return x3, y3


def point_mul(p: int, scalar: int, point: tuple[int, int] | None):
    out = None
    addend = point
    while scalar:
        if scalar & 1:
            out = point_add(p, out, addend)
        addend = point_add(p, addend, addend)
        scalar >>= 1
    return out


def probable_prime(n: int) -> bool:
    """A small fixed-base Miller-Rabin screen; deliberately not a proof."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
    for q in small:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in small:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def main() -> int:
    field = source("src/field.rs")
    scalar = source("src/scalar.rs")
    group = source("src/group.rs")
    ecmult = source("src/ecmult.rs")

    c_match = re.search(r"FIELD_C\s*:\s*u64\s*=\s*([0-9_]+)", field)
    if not c_match:
        fail("could not find FIELD_C")
    c = int(c_match.group(1).replace("_", ""))
    require("u64::MAX - FIELD_C + 1" in field, "FIELD_P is formed from the documented pseudo-Mersenne complement")
    n_limbs = parse_u64_array(scalar, "SCALAR_N")
    d_limbs = parse_u64_array(scalar, "SCALAR_D")
    require(len(n_limbs) == 6, "SCALAR_N has six limbs")
    require(len(d_limbs) == 4, "SCALAR_D has four limbs")

    n = sum(word << (64 * i) for i, word in enumerate(n_limbs))
    d = sum(word << (64 * i) for i, word in enumerate(d_limbs))
    p = (1 << 384) - c
    gx = 1
    gy = parse_concat_hex(group, "GENERATOR_Y")
    require("CURVE_B: u64 = 7" in group and "FieldVal::from_u64(1)" in group, "Rust curve coefficient and generator x-coordinate are 7 and 1")
    beta = parse_concat_hex(ecmult, "ENDO_BETA")
    lam = parse_concat_hex(ecmult, "ENDO_LAMBDA")
    neg_ay = parse_hex_limbs(ecmult, "ENDO_NEG_AY")
    by = parse_hex_limbs(ecmult, "ENDO_BY")
    g1 = parse_hex_limbs(ecmult, "ENDO_G1")
    g2 = parse_hex_limbs(ecmult, "ENDO_G2")

    require(p.bit_length() == 384 and n.bit_length() == 384, "field modulus and group order are both 384 bits")
    require(parse_main_hex("p") == p and parse_main_hex("n") == n, "Rust and Lean Main curve parameters match")
    require(parse_main_hex("gy") == gy, "Rust generator y-coordinate matches Lean Main")
    twist_m = parse_main_hex("m")
    require(2 * p + 2 == n + 3 * twist_m, "curve and twist orders satisfy the Lean twist-order identity")
    require(d == (1 << 384) - n, "SCALAR_D equals 2^384 - n")
    require(p % 12 == 7 and p % 4 == 3 and p % 3 == 1, "field congruences required by the construction hold")
    require((gy * gy - (gx * gx * gx + 7)) % p == 0, "generator lies on y^2 = x^3 + 7")
    require(gy < p - gy, "published generator y-coordinate is the smaller square root")
    require(point_mul(p, n, (gx, gy)) is None, "independent affine multiplication gives n*G = infinity")
    require(beta != 1 and pow(beta, 3, p) == 1, "beta is a nontrivial cube root of unity in F_p")
    require(lam != 1 and pow(lam, 3, n) == 1, "lambda is a nontrivial cube root of unity modulo n")
    phi_g = (beta * gx % p, gy)
    require(point_mul(p, lam, (gx, gy)) == phi_g, "endomorphism map on G agrees with [lambda]G")
    require(g1 == ((1 << 576) * by + n // 2) // n, "ENDO_G1 is the documented rounded reciprocal")
    require(g2 == ((1 << 576) * neg_ay + n // 2) // n, "ENDO_G2 is the documented rounded reciprocal")

    # Cross-check the Lean proof's primality claims with an independent,
    # deliberately non-certifying fixed-base screen.
    require(probable_prime(p), "p passes independent Miller-Rabin screen (not a proof)")
    require(probable_prime(n), "n passes independent Miller-Rabin screen (not a proof)")

    print("\nThis script checks constants and algebraic identities only.")
    print("Primality is formally established by Lean; Miller-Rabin here is only a cross-check.")
    print("No Rust source semantics, group implementation, Schnorr security, or side-channel property is proved by this script.")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (AssertionError, ValueError, OverflowError) as exc:
        fail(str(exc))
