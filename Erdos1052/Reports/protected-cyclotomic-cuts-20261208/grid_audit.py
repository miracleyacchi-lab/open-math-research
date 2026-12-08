"""Independent stdlib grid check. No symbolic algebra or parent audit imports.

All observations are finite regression controls, not a proof of the protected
analytic cut law and not H2 witnesses. Fraction arithmetic is exact.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd
import json


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def prime_list(n):
    ans = []
    p = 2
    while p * p <= n:
        while n % p == 0:
            ans.append(p)
            n //= p
        p += 1
    if n > 1:
        ans.append(n)
    return ans


@lru_cache(None)
def factorizations(n):
    if n == 1:
        return ((),)
    out = []
    for d in divisors(n):
        if d >= 3:
            for rest in factorizations(n // d):
                out.append((d,) + rest)
    return tuple(out)


def prefix(factors):
    p = [1]
    for f in factors:
        p.append(p[-1] * f)
    return p


def increments(p):
    return [1] + [p[i] - p[i - 1] for i in range(1, len(p))]


def envelope(weights, t):
    return sum((min(t, w) for w in weights), Q(0))


def knots(*profiles):
    p = sorted({Q(0), Q(1)} | {w for profile in profiles for w in profile})
    return sorted(set(p) | {(a + b) / 2 for a, b in zip(p, p[1:])})


def normalized_grid(a, b):
    u, v = prefix(a), prefix(b)
    aa, bb = increments(u), increments(v)
    n = u[-1] * v[-1]
    return [Q(x * y, n) for x in aa for y in bb]


def factor_maps(u, v):
    """B_ij as exact signed multiplicity maps of F_n=X^n+1."""
    out = [{1: 1}]
    for i in range(1, len(u)):
        out.append({u[i]: 1, u[i - 1]: -1})
    for j in range(1, len(v)):
        out.append({v[j]: 1, v[j - 1]: -1})
    for i in range(1, len(u)):
        for j in range(1, len(v)):
            c = Counter()
            c[u[i] * v[j]] += 1
            c[u[i - 1] * v[j - 1]] += 1
            c[u[i] * v[j - 1]] -= 1
            c[u[i - 1] * v[j]] -= 1
            out.append(dict(c))
    return out


def map_value(m, x):
    ans = Q(1)
    for n, sign in m.items():
        ans *= Q(x ** n + 1) ** sign
    return ans


def geometric_ceiling(q, t):
    if t == 0:
        return Q(0)
    m, tail = 0, Q(1)
    while Q(q - 1, q) * tail > t:
        m += 1
        tail /= q
    return m * t + tail


counts = Counter()
profiles = []
for u in range(1, 42, 2):
    for v in range(1, 42, 2):
        if gcd(u, v) == 1:
            profiles.extend(product(factorizations(u), factorizations(v)))

# Explicit arbitrarily many prime axes in a fixed profile; no huge powers
# are evaluated for these maps.
profiles.extend([
    ((13, 11, 3), (19, 17, 5)),
    ((11, 11, 3, 3), (13, 7, 5)),
    ((143, 9), (95, 49)),
    ((11, 11, 11), (13, 13, 13)),
    ((5, 3), (7,)),
])

for a, b in profiles:
    u, v = prefix(a), prefix(b)
    assert gcd(u[-1], v[-1]) == 1
    k = u[-1] * v[-1]
    maps = factor_maps(u, v)
    total = Counter()
    for f in maps:
        total.update(f)
        assert sum(n * z for n, z in f.items()) > 0
        counts['positive_factor_degrees'] += 1
    assert {n: z for n, z in total.items() if z} == {k: 1}
    counts['exact_multiplicity_telescopes'] += 1
    aa, bb = increments(u), increments(v)
    degrees = [x * y for x in aa for y in bb]
    assert sorted(degrees) == sorted(sum(n * z for n, z in f.items()) for f in maps)
    assert sum(degrees) == k
    weights = [Q(d, k) for d in degrees]
    assert sum(weights) == 1
    counts['tensor_degree_sums'] += 1

    concat = [Q(x, k) for x in aa] + [Q(y, v[-1]) for y in bb[1:]]
    revconcat = [Q(y, k) for y in bb] + [Q(x, u[-1]) for x in aa[1:]]
    opt = normalized_grid(tuple(sorted(prime_list(u[-1]), reverse=True)),
                          tuple(sorted(prime_list(v[-1]), reverse=True)))
    for t in knots(weights, concat, revconcat, opt):
        w = envelope(weights, t)
        assert w >= envelope(concat, t)
        assert w >= envelope(revconcat, t)
        assert envelope(opt, t) >= w
        counts['grid_vs_two_concatenations'] += 2
        counts['axis_order_optimization'] += 1
        if len(a) and len(b) and 0 < t < max(Q(y, v[-1]) for y in bb[1:]):
            assert w > envelope(concat, t)
            counts['strict_grid_improvements'] += 1

    for factors in (a, b):
        if factors:
            p = prefix(factors)
            ws = [Q(x, p[-1]) for x in increments(p)]
            q = min(factors)
            tests = knots(ws, [Q(q - 1, q ** j) for j in range(1, len(factors) + 3)])
            for t in tests:
                assert envelope(ws, t) <= geometric_ceiling(q, t)
                counts['chain_geometric_ceiling'] += 1

    if k <= 100:
        for x in (2, 5):
            value = Q(1)
            for m in maps:
                cell = map_value(m, x)
                assert cell.denominator == 1 and cell > 1
                value *= cell
                counts['exact_integer_factor_values'] += 1
            assert value == x ** k + 1
            counts['exact_value_telescopes'] += 1
            for i in range(1, len(u)):
                for j in range(1, len(v)):
                    y = x ** (u[i - 1] * v[j - 1])
                    uu, vv = u[i] // u[i - 1], v[j] // v[j - 1]
                    d = Q((y ** (uu * vv) + 1) * (y + 1),
                          (y ** uu + 1) * (y ** vv + 1))
                    assert d.denominator == 1 and gcd(d.numerator, y + 1) == 1
                    counts['protected_cell_gcd_values'] += 1

for u in (3, 5, 7, 11, 13, 15, 17, 21, 25, 35):
    for v in (3, 5, 7, 11, 13, 15, 17, 21, 25, 35):
        if u < v or gcd(u, v) != 1:
            continue
        grid = normalized_grid((u,), (v,))
        chain = [Q(1, u * v), Q(u - 1, u * v), Q(v - 1, v)]
        a, b = Q(v - 1, u * v), Q((u - 1) * (v - 1), u * v)
        for t in knots(grid, chain, [a, b, a + b]):
            gain = t if t <= a else a if t <= b else a + b - t if t <= a + b else Q(0)
            assert envelope(grid, t) - envelope(chain, t) == gain
            counts['four_cell_gain_formula'] += 1

assert sorted(d.numerator for d in normalized_grid((5, 3), (7,)) if d.denominator == 105) == [1, 4]
example = sorted([x * y for x in increments(prefix((5, 3))) for y in increments(prefix((7,)))])
assert example == [1, 4, 6, 10, 24, 60]

print(json.dumps({
    'status': 'PASS',
    'counts': dict(sorted(counts.items())),
    'grid_profiles': len(profiles),
    'example_K105_degrees': example,
    'arithmetic': 'Python standard library, exact integers, Fraction and F_n multiplicity maps',
    'scope': 'Finite algebraic controls only. No analytic theorem or H2 witness is certified by this script.'
}, indent=2, sort_keys=True))
