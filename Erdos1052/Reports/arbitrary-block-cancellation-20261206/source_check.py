#!/usr/bin/env python3
"""Exact, standard-library checks for the source-history audit.

Known E controls are outside H2.  The finite checks are not an H2 proof.
No search for new unitary perfect numbers is performed.
"""
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, prod
import json
from pathlib import Path


def factor(n):
    out = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def val(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def abundance(S):
    return prod((Fraction(p + 1, p) for p in S), start=Fraction(1))


def check_E(a, e, P):
    P = set(P)
    assert all(factor(p) == {p: 1} and p not in (2, 5) for p in P)
    assert (2**a + 1) * (5**e + 1) * prod(p + 1 for p in P) == 2**(a + 1) * 5**e * prod(P)
    parents = {}
    children = {}
    for p in P:
        fp = {q: b for q, b in factor(p + 1).items() if q not in (2, 5)}
        assert all(q in P and b == 1 and q < p for q, b in fp.items())
        children[p] = set(fp)
        for q in fp:
            assert q not in parents
            parents[q] = p
    sources = []
    source_roots = set()
    for beta, n in ((2, a), (5, e)):
        gamma = 7 - beta
        Q = beta**n + 1
        sf = factor(Q)
        roots = {q for q in sf if q not in (2, 5)}
        assert all(sf[q] == 1 and q in P and q not in parents and q not in source_roots for q in roots)
        source_roots |= roots
        c = val(Q, gamma)
        assert Q == gamma**c * prod(roots)
        D = set()
        stack = list(roots)
        while stack:
            p = stack.pop()
            assert p not in D
            D.add(p)
            stack.extend(children[p])
        H = sum(val(p + 1, beta) for p in D)
        W = sum(val(p + 1, gamma) for p in D)
        d, k = n - H, c + W
        t = gamma**k - beta**d
        assert d >= 1 and t >= 1
        assert abundance(D) < 2
        cuts = []
        labels = sorted(D)
        for mask in range(1 << len(labels)):
            A = {p for i, p in enumerate(labels) if mask >> i & 1}
            if any(p in parents and parents[p] not in A for p in A):
                continue
            I = D - A
            h = sum(val(p + 1, beta) for p in I)
            w = sum(val(p + 1, gamma) for p in I)
            R = prod(p for p in I if p not in parents or parents[p] not in I)
            V = beta**h * gamma**w
            delta = V - R
            M = gamma**(k - w) * R
            u = M - beta**(d + h)
            assert u > 0 and delta >= 0
            assert u + gamma**(k - w) * delta == beta**h * t
            g = gcd(u, delta)
            assert g == gcd(t, delta) and t % g == 0
            assert beta**sum(val(p + 1, beta) for p in A) * M == Q * abundance(A)
            if not A:
                assert u == 1 and g == 1
            if not I:
                assert delta == 0 and u == g == t
            cuts.append({'A': A, 'I': I, 'R': R, 'V': V, 'delta': delta, 'u': u, 'g': g})
        pair_count = 0
        for C, E in combinations(cuts, 2):
            U, Z = C['A'] - E['A'], E['A'] - C['A']
            f, z = abundance(U), abundance(Z)
            Dnum = abs(f.numerator * z.denominator - z.numerator * f.denominator)
            root_cost = f.denominator * z.denominator
            assert 0 < Dnum < root_cost
            m = gcd(C['g'], E['g'])
            assert Dnum % m == 0
            assert C['g'] * E['g'] <= t * m < t * root_cost
            pair_count += 1
        sources.append({'beta': beta, 'D': D, 'd': d, 'k': k, 't': t, 'cuts': cuts, 'pair_count': pair_count})
    assert sources[0]['D'].isdisjoint(sources[1]['D'])
    assert sources[0]['D'] | sources[1]['D'] == P
    X = val(2**a + 1, 5) + sum(val(p + 1, 5) for p in sources[0]['D'])
    Y = sum(val(p + 1, 2) for p in sources[1]['D'])
    assert sources[0]['t'] == 5**X - 2**Y
    assert sources[1]['t'] == 2**(Y + 1) - 5**X
    assert sum(s['t'] for s in sources) == 2**Y
    assert gcd(*(s['t'] for s in sources)) == 1
    return {'a': a, 'e': e, 'n': 2**a * 5**e * prod(P), 'X': X, 'Y': Y, 'sources': sources}


fixtures = [
    check_E(2, 1, [3]),
    check_E(6, 1, [3, 7, 13]),
    check_E(18, 4, [3, 7, 11, 13, 19, 37, 79, 109, 157, 313]),
]

# True source equality need not force nonterminal cancellation > 1.
five_small = fixtures[1]['sources'][1]
assert five_small['t'] == 3
assert [(sorted(c['A']), c['g']) for c in five_small['cuts']] == [([], 1), ([3], 3)]

# Arbitrary-depth block adjacency need not exclude a shared prime level.
# Exact E(18,4), not merely a relaxed transfer-target forest.
binary = fixtures[2]['sources'][0]
base = next(c for c in binary['cuts'] if c['I'] == {7, 19, 37})
terminal = next(c for c in binary['cuts'] if not c['I'])
assert base['g'] == terminal['g'] == 61
assert base['R'] == 259 and base['V'] == 320
assert abundance(base['I']) == Fraction(320, 259)
assert 61 == 320 - 259 < 259

# The coupled transfer identities use exact integers, never floating logs.
transfer_rows = 0
low_level_rows = 0
Lambda = 1
levels = []
for B in range(2, 101):
    Lambda = lcm(Lambda, B)
    levels.append((B, Lambda))
for X in range(1, 301):
    P5 = 5**X
    Y = P5.bit_length() - 1
    S = 2**Y
    t2, t5 = P5 - S, 2*S - P5
    assert 0 < t2 < S and 0 < t5 < S
    assert t2 + t5 == S and gcd(t2, t5) == 1
    assert gcd(t2 * t5, 10) == 1
    assert t2 * t5 >= S - 1
    # A rational weaker form of the optimal 1-1/sqrt(2) normalized-gap bound.
    assert max(Fraction(t2, P5), Fraction(t5, 2*S)) > Fraction(2, 7)
    transfer_rows += 1
    for B, Lambda in levels:
        assert gcd(t2, Lambda) * gcd(t5, Lambda) == gcd(t2 * t5, Lambda)
        low_level_rows += 1

summary = {
    'status': 'PASS',
    'scope': 'Known exact E outside H2 and finite arithmetic regressions; no H2 solution or universal theorem proved by testing.',
    'known_controls': [
        {'a': f['a'], 'e': f['e'], 'n': str(f['n']), 'X': f['X'], 'Y': f['Y'],
         'sources': [{'beta': s['beta'], 't': s['t'], 'cut_count': len(s['cuts']), 'all_pair_checks': s['pair_count']} for s in f['sources']]}
        for f in fixtures
    ],
    'nonterminal_large_g_not_forced': {'a': 6, 'e': 1, 'beta': 5, 't': 3, 'cut_g_values': [1, 3]},
    'arbitrary_block_half_density_counterexample': {
        'a': 18, 'e': 4, 'beta': 2, 'base_cut': sorted(base['A']),
        'block': sorted(base['I']), 'g_values': [base['g'], terminal['g']],
        'level': 61, 'level_density': '1', 'block_abundance': '320/259', 'difference': 61,
    },
    'transfer_identity_rows': transfer_rows,
    'truncated_prime_power_identity_rows': low_level_rows,
}
output = Path(__file__).with_suffix('.json')
output.write_text(json.dumps(summary, indent=2, sort_keys=True) + '\n')
print(json.dumps(summary, indent=2, sort_keys=True))
