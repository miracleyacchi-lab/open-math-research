"""Exact checks of controls falsifying intermediate proof claims.

These are not H2 solutions (their e values are 1 and 4), finite-exclusion
searches, checks of an infinite family, or substitutes for the paper proofs.
Run with Python 3; only the standard library is used.
"""
from fractions import Fraction
from math import isqrt, prod
import json


def prime(p):
    return p >= 2 and all(p % q for q in range(2, isqrt(p) + 1))


def valuation(m, p):
    result = 0
    while m % p == 0:
        m //= p
        result += 1
    return result


def abundance(support):
    return prod((Fraction(p + 1, p) for p in support), start=Fraction(1))


def row(p):
    h, w = valuation(p + 1, 2), valuation(p + 1, 5)
    rest = (p + 1) // (2**h * 5**w)
    return h, w, rest


def roots(support):
    supplied = {q for p in support for q in support if (p + 1) % q == 0}
    return support - supplied


def exact_balance(a, e, support):
    return ((2**a + 1) * (5**e + 1) * prod(p + 1 for p in support)
            == 2**(a + 1) * 5**e * prod(support))


p_small = {3, 7, 13}
p_wall = {3, 7, 11, 13, 19, 37, 79, 109, 157, 313}
assert all(prime(p) for p in p_wall | p_small | {31})
assert exact_balance(6, 1, p_small)
assert exact_balance(18, 4, p_wall)
assert (2**18 + 1) == 5 * 13 * 37 * 109
assert (5**4 + 1) == 2 * 313

prefixes = [set(), {7}, {7, 13}]
binary_defects = []
for s in prefixes:
    h = sum(row(p)[0] for p in s)
    w = sum(row(p)[1] for p in s)
    r = prod(roots(s))
    binary_defects.append(5**(1 - w) * r - 2**(2 + h))
assert binary_defects == [1, 3, 1]

global_prefixes = [{3}, {3, 7}, p_wall - {157, 313},
                   p_wall - {313}, p_wall]
expected = [(4, 3, 1), (32, 21, 5), (8192000, 4141891, 45891),
            (16384000, 8231353, 39353), (32768000, 16410277, 26277)]
global_defects = []
for s in global_prefixes:
    h = sum(row(p)[0] for p in s)
    w = sum(row(p)[1] for p in s)
    m = 2**h * 5**w
    r = prod(roots(s))
    global_defects.append((m, r, r - m // 2))
assert global_defects == expected

enlarged = p_wall | {31}
for p in enlarged:
    ordinary = row(p)[2]
    assert ordinary == prod(q for q in enlarged if ordinary % q == 0)
for q in enlarged:
    assert sum((p + 1) % q == 0 for p in enlarged) <= 1
f_enlarged = abundance(enlarged)
assert f_enlarged == Fraction(1048576000, 508718587)
assert f_enlarged - 2 == Fraction(31138826, 508718587)
assert f_enlarged > 2

result = {
    "status": "PASS",
    "scope": "Exact finite controls for failed intermediate claims only",
    "positive_E_controls": [[6, 1], [18, 4]],
    "H2_controls": 0,
    "binary_defects": binary_defects,
    "global_defects": global_defects,
    "enlarged_local_abundance": str(f_enlarged),
    "enlarged_is_E_solution": False,
    "new_exclusions": 0,
    "general_finiteness_proved": False,
    "lean_run": False,
}
print(json.dumps(result, ensure_ascii=False, indent=2))
