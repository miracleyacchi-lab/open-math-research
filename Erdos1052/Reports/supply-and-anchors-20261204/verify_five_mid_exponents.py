"""Exclude five-anchor solutions at a=12,14,18,20,22 using exact abundancy."""
from collections import Counter
from fractions import Fraction
from itertools import product

from verify_five_anchor_gap import optimize
from verify_three_runs import exponent_at_base, prefixes, prime, valid_anchor

BINARY_FACTORS = {
    12: (17, 241),
    14: (5, 29, 113),
    18: (5, 13, 37, 109),
    20: (17, 61681),
    22: (5, 397, 2113),
}


def ancestors(q):
    while q % 2 and prime(q):
        yield q
        q = (q + 1) // 2


def legal(p, t):
    return valid_anchor(p, t) and (p % 3 == 1 or t % 2 == 0)


def solve(base, roots, ceiling, lower=1):
    """Return all ways the root factors complete base to the exact ceiling."""
    if base >= ceiling:
        return
    if len(roots) == 1:
        p = roots[0]
        deficit = ceiling / base - 1
        x = deficit.denominator
        if deficit.numerator == 1 and x >= lower:
            t = exponent_at_base(x, p)
            if t and legal(p, t):
                yield [(p, t)]
        return
    for p in roots:
        rest = tuple(q for q in roots if q != p)
        t, x = 1, p
        while x < lower:
            t += 1
            x *= p
        while base * (1 + Fraction(1, x)) ** len(roots) >= ceiling:
            if legal(p, t):
                for tail in solve(base * (1 + Fraction(1, x)), rest, ceiling, x):
                    yield [(p, t), *tail]
            t += 1
            x *= p


def geometric_factor(path):
    return Fraction(2 ** (len(path) - 1) * path[0], path[-1])


def examine(a, factors):
    assert all(prime(p) for p in factors)
    value = 1
    for p in factors:
        value *= p
    assert value == 2**a + 1
    mandatory = tuple(p for p in factors if p not in (5, 13))
    assert len(mandatory) == 2
    # Two different compulsory labels could in principle come from one root.
    # Here the finite inverse chains prove they require distinct new roots.
    pools = [set(ancestors(q)) for q in mandatory]
    assert pools[0].isdisjoint(pools[1])
    assert not (pools[0] | pools[1]).intersection({3, 5, 7, 13})
    if 13 in factors:
        assert set(ancestors(13)) == {7, 13}
    target = Fraction(2 * 2**a, 2**a + 1)
    stats = Counter()
    max_root_ceiling = 0
    for b, c in product(*(ancestors(p) for p in mandatory)):
        for left, right in product(prefixes(b), prefixes(c)):
            if mandatory[0] not in left or mandatory[1] not in right:
                continue
            if set(left).intersection(right):
                continue
            for seven in ((7,), (7, 13)):
                # If 13 is required independently, all five anchor roots are
                # already fixed; this subcase has no prime label above 20000.
                if 13 in factors and 13 not in seven:
                    assert a == 18
                    assert max((*left, *right, *max(prefixes(13), key=len))) < 20000
                    continue
                base = Fraction(8, 5) * Fraction(8, 7) * geometric_factor(seven)
                base *= geometric_factor(left) * geometric_factor(right)
                prefix, _ = optimize(base, (b, c), target, 0, None)
                if not prefix:
                    continue
                cutoff = 1 + 2 * prefix / (target - prefix)
                max_root_ceiling = max(max_root_ceiling, (cutoff.numerator - 1) // cutoff.denominator)
                used = {3, 5, *seven, *left, *right}
                stats['prefixes'] += 1
                for x in range(11, (cutoff.numerator - 1) // cutoff.denominator + 1, 2):
                    if x in used or not prime(x):
                        continue
                    for extra in prefixes(x):
                        if used.intersection(extra):
                            continue
                        stats['geometries'] += 1
                        for assignment in solve(base * geometric_factor(extra), (b, c, x), target):
                            print(a, left, right, seven, extra, assignment)
                            stats['exact'] += 1
    print(a, 'free root at most', max_root_ceiling, dict(stats))
    assert not stats['exact']


if __name__ == '__main__':
    for a, factors in BINARY_FACTORS.items():
        examine(a, factors)
