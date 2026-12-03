"""Independent exact enumeration for the unrestricted three-anchor theorem."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def prefixes(b):
    run = [b]
    while prime(run[-1]):
        yield tuple(run)
        run.append(2 * run[-1] - 1)


def v_two(n):
    return (n & -n).bit_length() - 1


def exponent_at_base(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e if n == 1 else 0


def valid_anchor(b, t):
    half = (b + 1) // 2
    return t > 1 or half == 2 or not prime(half)


def enumerate_three():
    stats = Counter()
    hits = []
    anchors = [p for p in range(7, 259) if prime(p)]
    for b, c in combinations(anchors, 2):
        for left, right in product(prefixes(b), prefixes(c)):
            if set(left) & set(right):
                continue
            stats["ordered geometries"] += 1
            lengths = len(left) + len(right) - 2
            fixed = F(8, 5) * 2 ** lengths * F(b, left[-1]) * F(c, right[-1])
            for odd_b, odd_c in product([False, True], repeat=2):
                # Every nonanchor costs one dyadic unit. 3 and 5 cost 2+1.
                a = 2 + lengths + (v_two(b + 1) if odd_b else 1)
                a += v_two(c + 1) if odd_c else 1
                if a < 7:
                    continue
                initial = fixed * (1 + F(1, 2 ** a))
                if initial >= 2:
                    continue
                stats["parity cases"] += 1
                for p, q, parity_p, parity_q in [(b, c, odd_b, odd_c), (c, b, odd_c, odd_b)]:
                    t = 1 if parity_p else 2
                    while initial * (1 + F(1, p ** t)) ** 2 >= 2:
                        if valid_anchor(p, t):
                            stats["smaller primary powers"] += 1
                            reciprocal = 2 / (initial * (1 + F(1, p ** t))) - 1
                            if reciprocal.numerator == 1 and reciprocal.denominator >= p ** t:
                                u = exponent_at_base(reciprocal.denominator, q)
                                if u >= 1 and bool(u % 2) == parity_q and valid_anchor(q, u):
                                    hits.append((a, left, right, p, t, q, u))
                        t += 2
    return stats, hits


if __name__ == "__main__":
    stats, hits = enumerate_three()
    print(dict(stats))
    print("three-anchor solutions with a >= 7", hits)
    assert not hits
