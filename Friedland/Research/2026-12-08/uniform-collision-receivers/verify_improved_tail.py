#!/usr/bin/env python3
"""Exact transcription checks for IMPROVED_BOTH_PARITY_TAIL.md.

The geometric inputs are paper theorems; this script does not prove them.
All checks here use integer or rational arithmetic.
"""
from __future__ import annotations

import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent


def ceildiv(n: int, d: int) -> int:
    assert d > 0
    return -(-n // d)


def endpoint(a: int) -> tuple[int, int]:
    return 4 * (3 * a // 7) - a, 4 * min((41 * a - 116) // 45, 10 * a // 11) - 3 * a


def zdim(a: int, nu: int, g: int) -> int:
    h = (a + nu - 2) // 2
    assert (nu * a + g) % 4 == 0
    return a * h * h - ((nu * a + g) // 4) * (a + 2 * h - 2)


def threshold(a: int, nu: int, g: int) -> int:
    return (a + nu - 2) // 2 + 2 * ceildiv(zdim(a, nu, g), g)


def theta(a: int, g: int) -> Fraction:
    return Fraction(a * (a - 2) ** 2, 2 * g) - Fraction(a - 2, 2)


def nu3_cap(a: int, g: int) -> bool:
    assert (3 * a + g) % 4 == 0
    k = (3 * a + g) // 4
    eps = 4 * (k % 2)
    return 45 * g <= 29 * a - 464 and 11 * g <= 7 * a - eps


def shifted_coefficients(coefficients: list[int], shift: int) -> list[int]:
    return [sum(coefficients[j] * math.comb(j, i) * shift ** (j - i)
                for j in range(i, len(coefficients)))
            for i in range(len(coefficients))]


def critical(a: int, m: int) -> tuple[int, int, int, int, int]:
    h1 = (a - 1) // 2
    nu = 1 if (m - h1) % 2 == 0 else 3
    h = (a + nu - 2) // 2
    q = (m - h) // 2
    D = a + 2 * m - 2
    r = ceildiv(a * m * m, D)
    k = r - a * q
    g = 4 * k - nu * a
    sigma = r * D - a * m * m
    assert q >= 0 and g > 0
    assert 0 <= sigma < D
    assert g * D == a * (a - 2) ** 2 + 4 * sigma
    assert q * g - zdim(a, nu, g) == sigma
    assert a * q + k == r
    return nu, q, k, g, sigma


def main() -> None:
    # Polynomial coefficient identities establish the stated positivity proof.
    p1 = [-5349120, 147042, -1517, 4]
    p2 = [-334320, 52318, 897]
    assert shifted_coefficients(p1, 257) == [142713, 159892, 1567, 4]
    assert shifted_coefficients(p2, 257) == [72357359, 513376, 897]
    symbolic_checks = 2
    endpoint_cases = critical_cases = large_endpoint_cases = 0
    examples = []
    displayed = {257, 259, 265, 275, 301, 501, 1001, 2001, 10001}
    for a in range(257, 100002, 2):
        g1, g3 = endpoint(a)
        assert 0 < g1 < a and 0 < g3 < a
        assert (a + g1) % 4 == 0 and (3 * a + g3) % 4 == 0
        assert 7 * g1 <= 5 * a < 7 * (g1 + 4)
        assert nu3_cap(a, g3) and not nu3_cap(a, g3 + 4)
        assert g1 >= g3 + 2
        m1, m3 = threshold(a, 1, g1), threshold(a, 3, g3)
        assert m1 < m3 and (m1 - m3) % 2 == 1
        assert theta(a, g1) <= m1 < theta(a, g1) + 2
        assert theta(a, g3) <= m3 < theta(a, g3) + 2
        assert theta(a, g3) - theta(a, g3 + 2) > 2
        start = m3 - 1
        simple = ceildiv(11 * a * a + 140 * a + 8400, 14)
        assert a <= m1 <= start <= simple
        assert g3 >= min(Fraction(29 * a - 640, 45), Fraction(7 * a - 40, 11))
        Q = Fraction(11 * a * a, 14) + 10 * a + 600
        F1 = Fraction(45 * a * (a - 2) ** 2, 2 * (29 * a - 640)) - Fraction(a - 2, 2) + 2
        F2 = Fraction(11 * a * (a - 2) ** 2, 2 * (7 * a - 40)) - Fraction(a - 2, 2) + 2
        assert Q - F1 == Fraction(sum(c * a ** i for i, c in enumerate(p1)), 14 * (29 * a - 640))
        assert Q - F2 == Fraction(sum(c * a ** i for i, c in enumerate(p2)), 14 * (7 * a - 40))
        assert max(F1, F2) < Q
        if a >= 1277:
            assert g3 == 4 * (10 * a // 11) - 3 * a
            sharp = ceildiv(77 * a * a + 83 * a + 1274, 98)
            assert start <= sharp
            large_endpoint_cases += 1
        oldg1 = 4 * (2 * a // 5) - a
        old = max(threshold(a, 1, oldg1), m3)
        assert start < old
        if a in displayed:
            examples.append(dict(a=a, G1_new=g1, G3=g3, previous_start=old,
                                 new_start=start, M1=m1, M3=m3, explicit_bound=simple))
        endpoint_cases += 1

        # Boundary tests exercise both parity classes and every nearby carry.
        # A deterministic sparse tail also checks large dimensions without
        # pretending that finitely many widths establish the general theorem.
        if a <= 5001 or a % 1000 in (1, 257, 999):
            widths = {a, a + 1, 2 * a, 3 * a, a * a, 2 * a * a}
            for center in (m1, m3, old, simple):
                widths.update(range(max(a, center - 8), center + 9))
            for m in sorted(widths):
                nu, q, k, g, sigma = critical(a, m)
                cap = g1 if nu == 1 else g3
                M = m1 if nu == 1 else m3
                assert (g <= cap) == (m >= M)
                if m >= start:
                    assert g <= cap and q * g >= zdim(a, nu, g)
                    assert 7 * g <= 5 * a if nu == 1 else nu3_cap(a, g)
                critical_cases += 1
            nu, _, _, g, _ = critical(a, start - 1)
            assert nu == 3 and g > g3

    expected = {257:54484, 259:55055, 265:58244, 275:62733, 301:74186,
                501:201610, 1001:788600, 2001:3139612, 10001:78591132}
    assert {e['a']:e['new_start'] for e in examples} == expected
    paper = HERE / 'IMPROVED_BOTH_PARITY_TAIL.md'
    result = {
        'status':'PASS',
        'scope':'Exact arithmetic and transcription controls; geometric inputs are independently reviewed paper theorems, not proved by this script.',
        'paper_sha256':hashlib.sha256(paper.read_bytes()).hexdigest(),
        'symbolic_shift_identities':symbolic_checks,
        'odd_axis_range':[257,100001],
        'endpoint_cases':endpoint_cases,
        'large_endpoint_cases':large_endpoint_cases,
        'critical_width_cases':critical_cases,
        'examples':examples,
    }
    (HERE / 'IMPROVED_TAIL_CHECKS.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='examples'},indent=2))


if __name__ == '__main__':
    main()
