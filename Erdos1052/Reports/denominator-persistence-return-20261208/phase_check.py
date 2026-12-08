"""Independent finite arithmetic audit; no prime-ray or H2 existence claim."""
from math import gcd, isqrt, lcm
import json


def order2(n):
    assert n > 1 and n % 2
    residue, order = 2 % n, 1
    while residue != 1:
        residue = 2 * residue % n
        order += 1
        assert order < n
    return order


def valuation(n, p):
    result = 0
    while n % p == 0:
        n //= p
        result += 1
    return result


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


counts = {"cases": 0, "p_divides_A": 0, "p_divides_B_translation": 0,
          "p_divides_B_identity": 0, "coprime_nonconstant": 0,
          "coprime_identity": 0, "orbit_steps": 0}


def audit(p, B, A, L=None, ord_Bp=None):
    assert prime(p) and p % 2 and B > 1 and B % 2 and A > 0 and A % 2 == 0
    assert gcd(A, B) == 1 and 0 < p * B - A < B
    L = order2(B) if L is None else L
    ord_Bp = order2(B * p) if ord_Bp is None else ord_Bp
    M = 2**L
    C = (M - 1) * (p * B - A) // B
    assert C * B == (M - 1) * (p * B - A) and C % 2 == 1

    # Direct affine iteration modulo p, independent of the predicted return.
    residue, observed = 0, None
    for j in range(1, p + 1):
        residue = (M * residue - C) % p
        counts["orbit_steps"] += 1
        # Independent closed endpoint evaluated modulo Bp before exact division.
        power_residue = pow(2, j * L, B * p)
        assert (power_residue - 1) % B == 0
        endpoint_residue = A * ((power_residue - 1) // B) % p
        assert residue == endpoint_residue
        if residue == 0:
            observed = j
            break
    assert observed is not None

    N = L if A % p == 0 else ord_Bp
    assert N % L == 0 and observed == N // L
    assert N == order2(B * p // gcd(A, p))
    assert N <= p * L
    if A % p == 0:
        counts["p_divides_A"] += 1
        assert B % p and observed == 1
    elif B % p == 0:
        tight = valuation(M - 1, p) == valuation(B, p)
        counts["p_divides_B_translation" if tight else "p_divides_B_identity"] += 1
        assert observed == (p if tight else 1)
        assert (C % p != 0) == tight
    else:
        counts["coprime_identity" if observed == 1 else "coprime_nonconstant"] += 1
        op = order2(p)
        assert ord_Bp == lcm(L, op)
        assert observed == op // gcd(op, L)
    counts["cases"] += 1
    return {"p": p, "B": B, "A": A, "L": L, "first_return": observed,
            "old_height": p * L, "exact_height": N}


for B in range(3, 102, 2):
    L = order2(B)
    for p in (p for p in range(3, 44, 2) if prime(p)):
        obp = order2(B * p)
        for r in range(1, B, 2):
            if gcd(r, B) == 1:
                audit(p, B, p * B - r, L, obp)

fixtures = [audit(7, 5, 34), audit(7, 11, 70), audit(3, 3, 8),
            audit(3, 21, 62), audit(3511, 3 * 3511, 3511 * (3 * 3511) - 1)]
print(json.dumps({"status": "all exact arithmetic checks passed", "counts": counts,
                  "fixtures": fixtures,
                  "scope": "modular arithmetic only; not actual prime paths or H2 witnesses"},
                 indent=2, sort_keys=True))
