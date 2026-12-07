#!/usr/bin/env python3
"""Finite exact regression checks, not a proof of H2 or global finiteness."""
from fractions import Fraction
from hashlib import sha256
from math import gcd, prod
from pathlib import Path
import json


def chi(s):
    assert s > 0 and s % 2 == 1
    return -1 if ((s*s-1)//8) % 2 else 1


def half(s, sign):
    return 2**s + sign*2**((s+1)//2) + 1


def main():
    fixtures = [
        ("6", [2, 3], False),
        ("60", [4, 3, 5], True),
        ("90", [2, 9, 5], False),
        ("87360", [64, 3, 5, 7, 13], True),
        ("Wall", [2**18, 3, 5**4, 7, 11, 13, 19, 37, 79, 109, 157, 313], True),
    ]
    rows = []
    prefix_count = 0
    for name, blocks, exact_E in fixtures:
        xs = sorted(blocks)
        k = len(xs)
        assert prod(Fraction(x+1, x) for x in xs) == 2
        B, f = 1, Fraction(1)
        for i, x in enumerate(xs):
            assert 2-f >= Fraction(1, B)
            assert 2-f < Fraction(2*(k-i), x)
            assert x <= 2*(k-i)*B
            B *= x
            f *= Fraction(x+1, x)
            assert B <= (2*k)**(2**(i+1)-1)
            prefix_count += 1
        assert B <= 2**(k*(2**k-1))
        rows.append({"label":name, "n":B, "k":k,
                     "a_bound":k*(2**k-1), "exact_E_control":exact_E,
                     "H2_control":False})
    gcd_count = 0
    canonical_count = 0
    for s in range(1, 64, 2):
        for t in range(1, 64, 2):
            g = gcd(s, t)
            for ep in (-1, 1):
                for de in (-1, 1):
                    z = ep*chi(s//g)
                    expected = half(g, z) if z == de*chi(t//g) else 1
                    assert gcd(half(s, ep), half(t, de)) == expected
                    gcd_count += 1
            assert gcd(half(s, -chi(s)), half(t, chi(t))) == 1
            assert gcd(half(s, -chi(s)), half(t, -chi(t))) == half(g, -chi(g))
            assert gcd(half(s, chi(s)), half(t, chi(t))) == half(g, chi(g))
            canonical_count += 3
    print(json.dumps({
        "status":"PASS", "H2_proved":False,
        "scope":"finite exact regressions; the universal proofs are in PROOF.md and BOUNDED_X.md",
        "known_unitary_perfect_controls":rows,
        "prefix_steps":prefix_count,
        "signed_gcd_pairs":gcd_count,
        "canonical_gcd_equalities":canonical_count,
        "odd_indices_tested":"1 through 63",
        "H2_controls":0,
        "script_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
    }, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
