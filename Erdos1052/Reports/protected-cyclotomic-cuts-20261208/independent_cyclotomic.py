#!/usr/bin/env python3
"""Independent exact controls for polynomial_review.md; standard library only.

No primary checker imports, no numeric Subspace Theorem checks, and no H2
solution search. Polynomials are tuples of integers in increasing degree order.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd
import json


def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return tuple(p)


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    c[i + j] += x * y
    return trim(c)


def divrem_monic(a, b):
    assert b[-1] == 1
    a = list(trim(a))
    if len(a) < len(b):
        return (0,), tuple(a)
    q = [0] * (len(a) - len(b) + 1)
    for shift in range(len(q) - 1, -1, -1):
        c = a[shift + len(b) - 1]
        q[shift] = c
        if c:
            for j, y in enumerate(b):
                a[shift + j] -= c * y
    return trim(q), trim(a)


def exact_div(a, b):
    q, r = divrem_monic(a, b)
    assert r == (0,), (len(a), len(b), r)
    return q


def power_plus(n):
    return (1,) + (0,) * (n - 1) + (1,)


def power_minus(n):
    return (-1,) + (0,) * (n - 1) + (1,)


@lru_cache(None)
def divisors(n):
    return tuple(d for d in range(1, n + 1) if n % d == 0)


@lru_cache(None)
def cyclo(n):
    p = power_minus(n)
    for d in divisors(n):
        if d < n:
            p = exact_div(p, cyclo(d))
    return p


def value(p, x):
    v = 0
    for c in reversed(p):
        v = v * x + c
    return v


def value_mod(p, x, m):
    v = 0
    for c in reversed(p):
        v = (v * x + c) % m
    return v


def compose_power(p, k):
    out = [0] * ((len(p) - 1) * k + 1)
    for i, c in enumerate(p):
        out[i * k] = c
    return trim(out)


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, int(n**0.5) + 1))


def radical(n):
    return prod(p for p in divisors(n) if is_prime(p))


def prod(items):
    out = 1
    for x in items:
        out *= x
    return out


def phi(n):
    return sum(gcd(i, n) == 1 for i in range(1, n + 1))


def weighted_cut(weights, t):
    return sum((min(t, w) for w in weights), Fraction(0))


counts = Counter()
examples = {}

# Two constructions, not a coefficient formula used as both sides:
# rational-polynomial exact division versus semigroup representation counts.
pair_profiles = [(u, v) for u in range(3, 32, 2)
                 for v in range(u + 2, 40, 2) if gcd(u, v) == 1]
for u, v in pair_profiles:
    k = u * v
    numerator = mul(power_plus(k), (1, 1))
    denominator = mul(power_plus(u), power_plus(v))
    q = exact_div(numerator, denominator)
    degree = (u - 1) * (v - 1)
    assert len(q) - 1 == degree and q[-1] == 1
    semigroup_coeff = tuple(c if n % 2 == 0 else -c
                           for n, c in enumerate(q))
    r = [0] * (degree + 1)
    for i in range(degree // u + 1):
        for j in range((degree - i * u) // v + 1):
            r[i * u + j * v] += 1
    assert max(r) == 1 and sum(semigroup_coeff) == 1
    for n, a in enumerate(semigroup_coeff):
        assert a == r[n] - (r[n - 1] if n else 0)
        counts['semigroup_coefficient_checks'] += 1
    companion = exact_div(power_plus(k), q)
    assert divrem_monic(companion, (1, 1))[1] == (0,)
    factors = [(1, 1), exact_div(power_plus(u), (1, 1)),
               exact_div(power_plus(v), (1, 1)), q]
    p = (1,)
    for f in factors:
        p = mul(p, f)
    assert p == power_plus(k)
    counts['four_factor_identities'] += 1
    if is_prime(u) and is_prime(v):
        assert q == cyclo(2 * k)
        counts['prime_pair_cyclotomic_identities'] += 1
    else:
        counts['composite_coprime_pairs'] += 1
    for j in range(1, degree + 1):
        if not q[j]:
            continue
        trunc = (0,) * j + q[j:]
        at_minus_one = value(trunc, -1)
        at_one = value(trunc, 1)
        assert at_minus_one == 1 - r[j - 1]
        assert at_minus_one in (0, 1)
        assert (at_one - at_minus_one) % 2 == 0
        counts['nonzero_leading_truncations'] += 1
        omitted = max(i for i in range(j) if q[i])
        if q[omitted] < 0:
            counts['negative_omission_candidates'] += 1
        if at_one % 2:
            for g in (1, 2, 7):
                assert value_mod(trunc, 5**g, 2) == 1
                counts['five_value_parity_checks'] += 1
            counts['odd_truncations'] += 1
        else:
            exact_div(trunc, (1, 1))
            counts['protected_linear_divisions'] += 1
    weights = [Fraction(d, k) for d in (1, u - 1, v - 1, degree)]
    old_u = [Fraction(d, k) for d in (1, u - 1, u * (v - 1))]
    old_v = [Fraction(d, k) for d in (1, v - 1, v * (u - 1))]
    assert sum(weights) == 1
    for t in [Fraction(j, k) for j in (1, u - 1, v - 1, degree, k)] + [Fraction(1, 3), Fraction(2, 3)]:
        new = weighted_cut(weights, t)
        assert new >= max(weighted_cut(old_u, t), weighted_cut(old_v, t))
        assert min(t, Fraction(1)) <= new <= 1
        counts['four_packet_refinement_checks'] += 1
    counts['coprime_pair_profiles'] += 1

# Prime-power composition and exact packet decomposition, independent of
# the representation construction above.
ks = sorted({p**a * q**b
             for p, q in [(3, 5), (7, 11), (11, 17)]
             for a in range(3) for b in range(3)
             if p**a * q**b <= 700})
seen_d = set()
for k in ks:
    weights = []
    total = (1,)
    for d in divisors(k):
        cp = cyclo(2 * d)
        total = mul(total, cp)
        weights.append(Fraction(phi(d), k))
        if d not in seen_d:
            rd = radical(d)
            assert cp == compose_power(cyclo(2 * rd), d // rd)
            assert len(cp) - 1 == phi(d)
            seen_d.add(d)
            counts['prime_power_compositions'] += 1
    assert total == power_plus(k)
    assert sum(weights) == 1
    for t in [Fraction(1, 100), Fraction(1, 10), Fraction(1, 2), Fraction(1)]:
        z = weighted_cut(weights, t)
        assert min(t, Fraction(1)) <= z <= 1
        counts['primitive_packet_cdf_checks'] += 1
    counts['primitive_packet_factorizations'] += 1

# Explicit comparison used in the paper.
k = 187
t = Fraction(16, 187)
new = weighted_cut([Fraction(d, k) for d in (1, 10, 16, 160)], t)
old = max(weighted_cut([Fraction(d, k) for d in weights], t)
          for weights in ((1, 10, 176), (1, 16, 170)))
assert new == Fraction(43, 187) and old == Fraction(33, 187)
examples['K187_t16_over187'] = {'new': str(new), 'best_old_chain': str(old)}

# A real polynomial boundary to the proposed universal primitive extension;
# not an actual source forest or H2 solution.
q = cyclo(210)
j = 43
trunc = (0,) * j + q[j:]
expected = (0,) * 43 + mul((1, 0, 1), (1, 0, -1, 1))
assert trim(trunc) == trim(expected)
assert q[max(i for i in range(j) if q[i])] < 0
assert value(trunc, 1) == 2
for d in divisors(105):
    if d < 105:
        assert divrem_monic(trunc, cyclo(2 * d))[1] != (0,)
        counts['R105_companion_nondivisions'] += 1
examples['R105_boundary'] = {'cut_degree': 43, 'P_at_one': 2,
                            'protected_companion_factor': False}

print(json.dumps({'status': 'PASS', 'counts': dict(sorted(counts.items())),
                  'examples': examples, 'dependencies': 'Python standard library only',
                  'h2_witnesses': 0,
                  'limits': ['Finite polynomial arithmetic only; not an analytic theorem proof.',
                             'No actual source forest construction or H2 witness is asserted.',
                             'Coprime pair theorem is proved symbolically for all fixed odd coprime pairs.',
                             'R105 is a boundary for the elementary filters, not a counterexample to H2.']},
                 indent=2, sort_keys=True))
