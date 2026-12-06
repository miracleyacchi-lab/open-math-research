"""Exact finite regressions for arbitrary Boolean cut cancellation.

This script checks the formulas; its finite fixtures are not a proof of H2.
Small source construction follows the independently re-run prior dual-residual
audit. The cube collision, packing, face, and height checks are new.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb, gcd, lcm, prod
import json
import platform
import sympy

COUNTS = Counter()
EXAMPLES = {}


def valuation(n, p):
    assert n > 0
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


@lru_cache(None)
def factor(n):
    return {int(p): int(v) for p, v in sympy.factorint(n).items()}


def abundance(vertices):
    return prod((Fraction(p + 1, p) for p in vertices), start=Fraction(1))


@lru_cache(None)
def prime_tree(root):
    parents, children = {}, {}

    def visit(p, parent):
        if p in parents:
            raise ValueError('ordinary-prime collision')
        fs = factor(p + 1)
        kids = tuple(sorted(q for q in fs if q not in (2, 5)))
        if any(fs[q] != 1 for q in kids):
            raise ValueError('repeated ordinary child')
        parents[p], children[p] = parent, kids
        for q in kids:
            visit(q, p)

    visit(root, None)
    return parents, children


def forest(roots):
    parents, children = {}, {}
    for p in roots:
        pp, cc = prime_tree(p)
        if parents.keys() & pp.keys():
            raise ValueError('ordinary-prime collision')
        parents.update(pp)
        children.update(cc)
    if len(parents) > 14 or abundance(parents) >= 2:
        raise ValueError('enumeration or abundance restriction')
    return tuple(sorted(roots)), parents, children


def source(beta, n):
    gamma = 7 - beta
    fs = factor(beta ** n + 1)
    roots = tuple(sorted(p for p in fs if p not in (2, 5)))
    if any(fs[p] != 1 for p in roots):
        raise ValueError('repeated ordinary source prime')
    host = forest(roots)
    d = n - sum(valuation(p + 1, beta) for p in host[1])
    k = valuation(beta ** n + 1, gamma) + sum(
        valuation(p + 1, gamma) for p in host[1])
    if d < 1 or not beta ** d < gamma ** k < 2 * beta ** d:
        raise ValueError('transfer restriction')
    return host, d, k


def tree_ideals(p, children):
    yield frozenset()
    for choices in product(*(tuple(tree_ideals(q, children))
                             for q in children[p])):
        yield frozenset({p}).union(*choices)


def subset_values(primes):
    return tuple(prod((Fraction(p + 1, p) for i, p in enumerate(primes)
                       if mask >> i & 1), start=Fraction(1))
                 for mask in range(1 << len(primes)))


@lru_cache(None)
def collision_moduli(primes):
    """Use disjoint changed subsets, not the valuation-capacity formula."""
    r = len(primes)
    vals = subset_values(primes)
    assert len(set(vals)) == len(vals)
    by_distance = [1] * (r + 1)
    for assignment in product(range(3), repeat=r):
        left = sum(1 << i for i, x in enumerate(assignment) if x == 1)
        right = sum(1 << i for i, x in enumerate(assignment) if x == 2)
        distance = (left | right).bit_count()
        if not distance:
            continue
        ratio = vals[left] / vals[right]
        diff = abs(ratio.numerator - ratio.denominator)
        assert diff > 0
        by_distance[distance] = lcm(by_distance[distance], diff)
    return tuple(lcm(*by_distance[1:min(2 * s, r) + 1])
                 for s in range(1, r + 1))


def check_cube(beta, d, k, primes, data, scope):
    r, gamma = len(primes), 7 - beta
    if not r:
        return
    count = 1 << r
    assert len(data) == count
    t = gamma ** k - beta ** d
    factors = [row['g'] for row in data]
    heights = [row['L'] for row in data]
    values = subset_values(primes)
    total_g = prod(factors)
    total_l = prod(heights)
    total_v = prod(row['V'] for row in data)
    V = data[0]['V']
    M = prod(beta ** valuation(p + 1, beta) *
             gamma ** valuation(p + 1, gamma) for p in primes)
    assert total_v * M ** (count // 2) == V ** count
    assert t ** (count // 2) % total_g == 0
    for B, C in combinations(range(count), 2):
        ratio = values[B] / values[C]
        delta = abs(ratio.numerator - ratio.denominator)
        assert delta % gcd(factors[B], factors[C]) == 0
        COUNTS['arbitrary_pair_gcd'] += 1
        if (B ^ C).bit_count() == 1:
            assert gcd(factors[B], factors[C]) == 1
            COUNTS['adjacent_coprimality'] += 1
    moduli = collision_moduli(primes)
    for s, D in enumerate(moduli, 1):
        ball = sum(comb(r, j) for j in range(s + 1))
        q = count // ball
        c = gcd(t, D)
        bound = t ** q * c ** (count // 2 - q)
        assert bound % total_g == 0
        # Integer form of the geometric-mean height inequality.
        assert (2 * gamma ** k) ** count * total_l * bound >= t ** count * total_v
        COUNTS['radius_product_divisibility'] += 1
        COUNTS['radius_height_inequalities'] += 1
        if bound < t ** (count // 2):
            COUNTS['strict_radius_bound_improvements'] += 1
        # Directly verify each prime-power support and its ball packing.
        for ell, exponent in factor(t).items():
            for level in range(1, exponent + 1):
                support = [B for B in range(count) if factors[B] % ell ** level == 0]
                assert len(support) <= count // 2
                if D % ell ** level:
                    assert all((B ^ C).bit_count() > 2 * s
                               for B, C in combinations(support, 2))
                    balls = [set(C for C in range(count)
                                 if (B ^ C).bit_count() <= s) for B in support]
                    assert sum(map(len, balls)) == len(set().union(*balls))
                    assert len(support) <= q
                    COUNTS['high_level_ball_packings'] += 1
                COUNTS['prime_power_levels'] += 1
    if r >= 2:
        pair_E = []
        for i, j in combinations(range(r), 2):
            p, q = primes[i], primes[j]
            E = lcm(q - p, p + q + 1)
            pair_E.append(E)
            facebound = t * gcd(t, E)
            for B in range(count):
                if B >> i & 1 or B >> j & 1:
                    continue
                vertices = (B, B | 1 << i, B | 1 << j, B | 1 << i | 1 << j)
                assert facebound % prod(factors[C] for C in vertices) == 0
                COUNTS['diamond_divisibility'] += 1
        E0 = gcd(*pair_E)
        c0 = gcd(t, E0)
        bound0 = (t * c0) ** (count // 4)
        assert bound0 % total_g == 0
        assert (2 * gamma ** k) ** count * total_l * bound0 >= t ** count * total_v
        COUNTS['all_faces_gcd_bound'] += 1
        if bound0 < t ** (count // 2):
            COUNTS['strict_face_bound_improvements'] += 1
        if r >= 3:
            for pp in combinations(primes, 3):
                zs = [(p - 1) // 2 for p in pp]
                vand = prod(abs(x - y) for x, y in combinations(zs, 2))
                assert vand % c0 == 0
                assert 4 * c0 <= (zs[-1] - zs[0]) ** 3
                COUNTS['vandermonde_checks'] += 1
        if primes == (7, 19, 31, 79) and beta == 2 and k == 3 and d == 6:
            E = lcm(*pair_E)
            EXAMPLES['relaxed_four_leaf_cube'] = {
                'scope': 'Complete leaf forest with relaxed transfer; not an exact source or H2 solution',
                'beta': beta, 'd': d, 'k': k, 't': t, 'primes': list(primes),
                'cube_size': count, 'gcd_t_E': gcd(t, E),
                'old_product_bound': t ** (count // 2),
                'new_radius_one_bound': t ** (count // (r + 1)),
                'actual_cancellation_product': total_g,
                'cancellation_factors': factors,
                'radius_modulus_gcds': [gcd(t, D) for D in moduli],
            }
    COUNTS['cubes'] += 1
    COUNTS['cube_vertices_with_repetitions'] += count
    COUNTS['cube_scope_' + scope] += 1
    COUNTS['dimension_' + str(r)] += 1


def check_forest(beta, host, d, k, scope):
    gamma = 7 - beta
    roots, parents, children = host
    vertices = frozenset(parents)
    b = {p: valuation(p + 1, beta) for p in vertices}
    c = {p: valuation(p + 1, gamma) for p in vertices}
    assert sum(c.values()) <= k
    cuts = tuple(frozenset().union(*parts)
                 for parts in product(*(tuple(tree_ideals(p, children)) for p in roots)))
    rows = {}
    for A in cuts:
        rest = vertices - A
        h, w = sum(b[p] for p in rest), sum(c[p] for p in rest)
        R = prod(p for p in rest if parents[p] not in rest)
        V = beta ** h * gamma ** w
        delta, u = V - R, gamma ** (k - w) * R - beta ** (d + h)
        t = gamma ** k - beta ** d
        assert delta >= 0 and u > 0 and gcd(u, beta) == 1
        assert u + gamma ** (k - w) * delta == beta ** h * t
        g = gcd(u, delta)
        assert t % g == 0 and gcd(g, 10) == 1
        L = max(delta // g, u // g)
        assert 2 * gamma ** k * g * L >= t * V
        rows[A] = dict(g=g, L=L, V=V, delta=delta, u=u)
        COUNTS['distinct_profile_cuts'] += 1
    for A in cuts:
        rest = vertices - A
        available = tuple(sorted(p for p in rest if parents[p] not in rest))
        if not available:
            continue
        cube = [rows[A | {p for i, p in enumerate(available) if mask >> i & 1}]
                for mask in range(1 << len(available))]
        check_cube(beta, d, k, available, cube, scope)


def main():
    for beta in (2, 5):
        for n in range(1, 37):
            try:
                host, d, k = source(beta, n)
            except ValueError:
                COUNTS['rejected_local_source_inputs'] += 1
                continue
            check_forest(beta, host, d, k, 'local_source')
            COUNTS['admitted_local_source_profiles'] += 1
    for a, e in ((2, 1), (6, 1), (18, 4)):
        h2, d2, k2 = source(2, a)
        h5, d5, k5 = source(5, e)
        P = set(h2[1]) | set(h5[1])
        assert not set(h2[1]) & set(h5[1])
        assert ((2 ** a + 1) * (5 ** e + 1) * prod(p + 1 for p in P)
                == 2 ** (a + 1) * 5 ** e * prod(P))
        for beta, host, d, k in ((2, h2, d2, k2), (5, h5, d5, k5)):
            check_forest(beta, host, d, k, 'known_exact_E_outside_H2')
        COUNTS['known_exact_E_controls'] += 1
    leaf_pool = (3, 7, 19, 31, 79, 127)
    for mask in range(1, 1 << len(leaf_pool)):
        roots = tuple(p for i, p in enumerate(leaf_pool) if mask >> i & 1)
        host = forest(roots)
        for beta in (2, 5):
            gamma = 7 - beta
            W = sum(valuation(p + 1, gamma) for p in host[1])
            found = 0
            for k in range(max(W, 1), 45):
                d = 0
                while beta ** (d + 1) < gamma ** k:
                    d += 1
                if d < 1 or not abundance(host[1]) < Fraction(gamma ** k, beta ** d) < 2:
                    continue
                check_forest(beta, host, d, k, 'relaxed_complete_forest')
                COUNTS['relaxed_forest_profiles'] += 1
                found += 1
                if found == 2:
                    break
    # Explicit strict-improvement fixture, independently of selection above.
    check_forest(2, forest((7, 19, 31, 79)), 6, 3, 'relaxed_complete_forest')
    COUNTS['relaxed_forest_profiles'] += 1
    assert EXAMPLES['relaxed_four_leaf_cube']['gcd_t_E'] == 1
    # Elementary counterexamples in the literature audit, not UPN counterexamples.
    assert (7 - 1) % 3 == 0 and (7 + 1) % 3 != 0
    assert valuation(3 ** 1 + 1, 2) == 2 > valuation(3 ** 2 + 1, 2) == 1
    assert (3 ** 2 + 1) % 5 == 0 and (3 ** 3 + 1) % 5 != 0
    COUNTS['literature_inference_counterexamples'] = 3
    print(json.dumps({
        'status': 'PASS', 'python': platform.python_version(),
        'sympy': sympy.__version__,
        'scope': 'Exact integer and Fraction regressions; local sources are not asserted to complete to H2. Known exact E controls lie outside H2. Relaxed complete forests are not source-equation witnesses. Counts overlap.',
        'counts': dict(sorted(COUNTS.items())), 'examples': EXAMPLES,
    }, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
