"""Exact controls for the effective coordinate bounds in WORD_EFFECTIVE.md."""

from itertools import product
from math import prod
from sympy import factorint, isprime


C = 5 * 37 * 109


def wall_poly(x, y):
    return -300 * C * x * y + 625 * C * y * y - 131072 * x * x + C - 2


def verify_known():
    known = (6, 60, 90, 87360, 146361946186458562560000)
    for n, expected in zip(known, (1, 1, 1, 2, 7)):
        factors = factorint(n)
        assert prod(p**t + 1 for p, t in factors.items()) == 2 * n
        anchors = sum(p % 2 and (t > 1 or (p+1)//2 == 2 or not isprime((p+1)//2))
                      for p, t in factors.items())
        assert anchors == expected
        print(f'known n={n} anchors={anchors}; product and valuations exact')


def check_wall(h, w, u):
    x, y = 2**h, 5**w
    f = C * (7 * x * y - u) - 2**16 * x*x - 1
    g = 2 * (157 * x * y - u) - 625 * y*y - 1
    v = wall_poly(x, y)
    assert 2*f-C*g == v
    assert (v - wall_poly(0, y)) % x == 0
    assert (v - wall_poly(x, 0)) % y == 0
    return f, g, v


def main():
    verify_known()
    assert check_wall(1, 0, 1) == (0, 0, 0)
    pairs = []
    for h, w in product(range(257), repeat=2):
        _, _, value = check_wall(h, w, h-w)
        if value == 0:
            pairs.append((h, w))
    print(f'Wall elimination, inclusive grid 0..256: {len(pairs)} hits {pairs}')
    assert pairs == [(1, 0)]
    count = 0
    for h, w in product(range(18), repeat=2):
        x, y = 2**h, 5**w
        # An actual vertical line, an actual horizontal line, and one isolated hit.
        v = (x-8)*(y-25)*((x-2)**2+(y-5)**2)
        assert (v == 0) == (h == 3 or w == 2 or (h,w) == (1,1))
        count += v == 0
    print(f'coordinate-line control, inclusive grid 0..17: {count} hits')


if __name__ == '__main__':
    main()
