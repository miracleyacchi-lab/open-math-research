"""Exact replay of four fully support-closed, dyadically balanced near misses."""
from fractions import Fraction
from math import isqrt, prod

WITNESSES = {
    7: (15, {3: 1, 5: 1, 7: 2, 11: 1, 13: 1, 43: 1, 83: 1, 263: 1, 331: 1}),
    8: (18, {3: 2, 5: 1, 7: 1, 11: 1, 13: 1, 19: 1, 37: 1, 71: 1,
             103: 1, 109: 1, 14629: 1}),
    9: (22, {3: 1, 5: 1, 7: 1, 19: 1, 47: 1, 151: 1, 199: 1, 397: 1,
             419: 1, 2113: 1, 3581: 1}),
    10: (25, {3: 1, 5: 1, 7: 2, 11: 1, 13: 1, 59: 1, 79: 1, 139: 1,
              251: 1, 1013: 1, 4051: 1, 17471: 1}),
}


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def verify(m, a, odd):
    powers = {2: a, **odd}
    assert all(prime(p) for p in powers)
    anchors = [p for p, t in odd.items() if t > 1 or (p+1)//2 == 2 or not prime((p+1)//2)]
    assert len(anchors) == m
    incoming = {p: 0 for p in powers}
    for p, t in powers.items():
        remaining = p ** t + 1
        for q in powers:
            while remaining % q == 0:
                remaining //= q
                incoming[q] += 1
        assert remaining == 1
    assert incoming[2] == a + 1
    deficiency = 2 - prod(1 + Fraction(1, p ** t) for p, t in powers.items())
    assert deficiency > 0
    differences = {p: incoming[p] - t for p, t in odd.items() if incoming[p] != t}
    assert differences
    return deficiency, differences


if __name__ == "__main__":
    for m, (a, odd) in WITNESSES.items():
        deficiency, errors = verify(m, a, odd)
        print(m, a, deficiency, "odd supply minus target", errors)
