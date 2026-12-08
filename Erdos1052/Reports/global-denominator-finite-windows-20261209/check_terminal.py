#!/usr/bin/env python3
"""Small exact regressions; reuses no new alphabet matrix calculation."""
from fractions import Fraction
from math import gcd, isqrt
import json


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def order(b):
    x, n = 2 % b, 1
    while x != 1:
        x, n = 2 * x % b, n + 1
    return n


t = Fraction(103, 125)
assert t**25 * 2**7 > 1
constant = 1 + 22275 * 592726 * t / (1 - t)**2
assert constant < 2**39

fixtures = [(3, 3), (5, 11), (7, 43), (11, 683), (13, 2731),
            (6, 13), (10, 41), (12, 241), (20, 61681),
            (18, 13), (18, 37), (18, 109), (16, 65537)]
rows, returns, results = 0, 0, []
for a, root in fixtures:
    assert prime(root) and ((1 << a) + 1) % root == 0
    b = ((1 << a) + 1) // root
    p, height, delta, endpoints = root, 0, 1, [root]
    period = order(b) if b > 1 else 0
    while True:
        z = p + 1
        h = (z & -z).bit_length() - 1
        child = z >> h
        if child in (1, 5) or not prime(child):
            break
        height += h
        rows += 1
        assert height < a
        if b > 1:
            v = delta + b
            assert h == (v & -v).bit_length() - 1
            delta = v >> h
            assert 0 < delta < b
            assert b * child == (1 << (a - height)) + delta
            assert h <= (b - 1).bit_length()
            if height % period == 0:
                returns += 1
                assert delta == 1
                assert child == ((1 << (a - height)) + 1) // b
        p = child
        endpoints.append(p)
    if b == 1:
        assert height == 0
    else:
        assert period % 2 == 0
        d = period // 2
        assert a % d == 0 and (a // d) % 2
        if d < a:
            assert b == (1 << d) + 1 and prime(a // d)
        assert height < 3 * period
    results.append({"a": a, "root": root, "B": b, "period": period,
                    "height": height,
                    "coprime_with_cofactor": all(gcd(p, b) == 1 for p in endpoints)})

print(json.dumps({"status": "passed", "window_constant_upper": str(constant),
                  "power_of_two_upper": 2**39, "source_fixtures": len(fixtures),
                  "pure_edges": rows, "complete_period_returns": returns,
                  "fixtures": results,
                  "scope": "local source-prime controls, not E solutions; old matrix not rerun"},
                 indent=2, sort_keys=True))
