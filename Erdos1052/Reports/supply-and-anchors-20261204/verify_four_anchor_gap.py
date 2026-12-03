"""Exact maxima of subcritical three-ray products and the fourth-root cutoff.

The reduction to singleton paths (3,5) and (7) or (7,13) for products at
least 999/500 is proved in FOUR_ANCHOR_GAP.md. There is no exponent cutoff.
"""
from fractions import Fraction
from math import isqrt


def prime(value):
    return value >= 2 and all(value % d for d in range(2, isqrt(value) + 1))


def prime_prefixes(root):
    path = []
    label = root
    while prime(label):
        path.append(label)
        yield tuple(path)
        label = 2 * label - 1


def maximum_below(target):
    minimum = Fraction(999, 500)
    common = Fraction(8, 5)
    assert Fraction(128, 65) * Fraction(152, 150) < minimum < target
    best = minimum
    witnesses = []
    for c in range(11, 151, 2):
        if not prime(c):
            continue
        for last in (7, 13):
            for path in prime_prefixes(c):
                if last == 13 and 13 in path:
                    continue
                baseline = common * Fraction(2 * 8, 13) if last == 13 else common * Fraction(8, 7)
                baseline *= Fraction(2 ** (len(path) - 1) * c, path[-1])
                if baseline >= target:
                    continue
                predecessor = (c + 1) // 2
                t = 2 if predecessor % 2 == 1 and prime(predecessor) else 1
                factor = baseline * (1 + Fraction(1, c**t))
                while factor >= target:
                    t += 1
                    factor = baseline * (1 + Fraction(1, c**t))
                if factor >= best:
                    witness = (last, path, t)
                    if factor > best:
                        best, witnesses = factor, []
                    witnesses.append(witness)
    assert witnesses
    return best, witnesses


def target(a):
    return Fraction(2 * 2**a, 2**a + 1)


def main():
    maxima = {}
    for a in (11, 12, 13, None):
        limit = target(a) if a else Fraction(2)
        best, witnesses = maximum_below(limit)
        assert best == (Fraction(8704, 4355) if a else Fraction(25088, 12545))
        maxima[a] = best
        print(f'a={a}, target={limit}, maximum={best}, witnesses={witnesses}')
    for a in range(11, 17):
        bound = maxima.get(a, maxima[None])
        assert bound < target(a)
        cutoff = 1 + 2 * bound / (target(a) - bound)
        print(f'a={a}, fourth root strictly below {cutoff}, integer cap {int(cutoff)}')
        assert cutoff < 107050


if __name__ == '__main__':
    main()
