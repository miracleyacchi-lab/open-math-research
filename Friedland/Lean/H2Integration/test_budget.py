"""Check the direct two-pole criterion against path lengths and prior branch tests.

All operations use exact integers. These tests describe coverage, independently
of the proof of sufficiency in Lean.
"""
from collections import Counter
from math import gcd
import unittest


def gate(a, g, u, d):
    return (a*d <= g*u and a <= g + gcd(a, g)) or (u*g <= d*a and u <= d + gcd(u, d))


def local_test(b, r, width, owners):
    a, g = 2*b-r, 3*r-5*b
    u = owners-width
    d = width-3*u
    return d <= 0 or u <= d or (a-g)*d <= owners or gate(a, g, u, d)


def outside_split(limit):
    for b in range(5, limit+1):
        for c in range(b+2, 2*(b-1)):
            r = (3*b*c+b+c)//(b+c+1)
            if not (5*b < 3*r and 4*r < 7*b and 3*r < 4*c and 5*c < 4*r
                    and r < (7*b-4*r)*(4*c-3*r)):
                continue
            a, g, u, d = 2*b-r, 3*r-5*b, r-c, 4*c-3*r
            if 12*b <= 7*r and gate(a, g, u, d):
                continue
            if (26*b < 15*r and local_test(b, r, b+1, b+a)
                    and local_test(b, r, c-b-1, 2*r-3*b)):
                continue
            yield b, c, r, a, g, u, d


def path_lengths(length, count):
    t, x = divmod(length, count)
    return (t+1,)*x + (t,)*(count-x)


def budget(a, g, u, d):
    t, x = divmod(g, a-g)
    v, z = divmod(d, u-d)
    return t != v or (a-g-x)*z <= 4*u+d


class TwoPoles(unittest.TestCase):
    def test_nullity(self):
        # The exact count is sum of positive differences over every pair of paths.
        for k in range(1, 10):
            for j in range(1, 9):
                for g in range(k, 6*k):
                    for d in range(1, 6*j):
                        a, u = k+g, j+d
                        if a*d > g*u+4*u+d:
                            continue
                        left = path_lengths(g, k)
                        right = path_lengths(d, j)
                        cost = sum(max(s-l, 0) for l in left for s in right)
                        self.assertEqual(budget(a, g, u, d), cost <= 4*u+d)

    def test_coverage(self):
        count = Counter()
        for b, c, r, a, g, u, d in outside_split(1200):
            if 12*b <= 7*r and budget(a, g, u, d):
                count['same' if g//(a-g) == d//(u-d) else 'different'] += 1
            else:
                count['remaining'] += 1
        self.assertEqual(count, dict(same=17366, different=10914, remaining=72931))


if __name__ == '__main__':
    unittest.main()
