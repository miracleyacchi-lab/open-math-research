"""Check the four-anchor reduction beyond greatest prime 20000."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

from verify_three_runs import prefixes, prime, v_two, valid_anchor


SMALL_LIMIT = 20000
ROOT_LIMIT = 107050


def prior_geometries(first_large_root):
    small_roots = [b for b in range(7, 259) if prime(b)]
    threshold = Fraction(4096, 2049) * Fraction(first_large_root - 1, first_large_root + 1)
    answer = []
    for b, c in combinations(small_roots, 2):
        for left, right in product(prefixes(b), prefixes(c)):
            if set(left) & set(right):
                continue
            length = len(left) + len(right) - 2
            limit = Fraction(8, 5) * 2 ** length * Fraction(b, left[-1]) * Fraction(c, right[-1])
            if limit >= 2:
                continue
            for odd_b, odd_c in product([False, True], repeat=2):
                min_t = (1 if valid_anchor(b, 1) else 3) if odd_b else 2
                min_u = (1 if valid_anchor(c, 1) else 3) if odd_c else 2
                upper = limit * (1 + Fraction(1, b ** min_t)) * (1 + Fraction(1, c ** min_u))
                if upper < threshold:
                    continue
                offset = 2 + length + (v_two(b + 1) if odd_b else 1)
                offset += v_two(c + 1) if odd_c else 1
                answer.append(({3, 5, *left, *right}, offset))
    return answer


def binary_block_fits(a, small_support, large_run):
    remaining = 2 ** a + 1
    for p in small_support | set(large_run):
        while remaining % p == 0:
            remaining //= p
    return remaining == 1 and (2 ** a + 1) % 9 != 0 and (2 ** a + 1) % 25 != 0


def verify_large_label():
    first = next(b for b in range(3, SMALL_LIMIT, 2) if prime(b)
                 and any(run[-1] > SMALL_LIMIT for run in prefixes(b)))
    assert first == 1531
    options = prior_geometries(first)
    print("first anchor reaching a label above 20000", first)
    print("small prefix and parity cases", len(options))

    counts = Counter()
    exponents = set()
    for x in range(first, ROOT_LIMIT + 1, 2):
        if not prime(x):
            continue
        for large_run in prefixes(x):
            if large_run[-1] <= SMALL_LIMIT:
                continue
            counts["large prefixes"] += 1
            for small_support, offset in options:
                for h in [1, v_two(x + 1)]:
                    a = offset + len(large_run) - 1 + h
                    if a < 11:
                        continue
                    counts["binary tests"] += 1
                    exponents.add(a)
                    if binary_block_fits(a, small_support, large_run):
                        counts["binary fits"] += 1
    print("tested binary exponents", sorted(exponents))
    print("large prefixes", counts["large prefixes"])
    print("binary tests", counts["binary tests"])
    print("binary fits", counts["binary fits"])
    assert counts["binary fits"] == 0


if __name__ == "__main__":
    verify_large_label()
