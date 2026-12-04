"""Exact finite examples for dyadic balance and subcritical abundancy."""
from fractions import Fraction
from math import gcd, isqrt, prod


def trial_prime(p):
    return p >= 2 and all(p % n for n in range(2, isqrt(p) + 1))


PRIME_FACTORS = {
    419803: [61, 37],
    582971: [601, 97],
    1679213: [419803],
    9710629: [5431],
    52467391: [582971],
    19440679259: [9710629],
    67692445179839: [19440679259],
    108922026983239: [1679213, 293],
    135384890359679: [67692445179839],
    251281809186008574133: [108922026983239],
    131306304262912036378902619: [251281809186008574133],
}


def certify_pocklington(n):
    if n < 100000:
        assert trial_prime(n)
        return
    factors = PRIME_FACTORS[n]
    assert len(set(factors)) == len(factors)
    known = prod(factors)
    assert (n - 1) % known == 0 and known ** 2 > n
    assert pow(2, n - 1, n) == 1
    for q in factors:
        certify_pocklington(q)
        assert gcd(pow(2, (n - 1) // q, n) - 1, n) == 1


def mersenne_padding():
    exponent = 1279
    candidate = 2 ** exponent - 1
    state = 4
    for _ in range(exponent - 2):
        state = (state * state - 2) % candidate
    assert trial_prime(exponent) and state == 0
    return candidate


def proth_above(threshold):
    """Find a certified prime above threshold, in the class 2 mod 3."""
    bound = threshold.numerator // threshold.denominator
    h = max(2, (bound.bit_length() + 1) // 2)
    while True:
        stride = 2 ** h
        k = max(1, (bound - 1) // stride + 1)
        if k % 2 == 0:
            k += 1
        while k < stride:
            p = k * stride + 1
            if p % 3 == 2:
                for base in range(2, 18):
                    if pow(base, (p - 1) // 2, p) == p - 1:
                        return p, h, k, base
            k += 2
        h += 1


def v_two(x):
    return (x & -x).bit_length() - 1


def main():
    # Four admissible disjoint starting paths: (3,5),(7,13),(97,193),(12547).
    roots = [3, 7, 97, 12547]
    labels = [3, 5, 7, 13, 97, 193, 12547]
    assert all(trial_prime(p) for p in labels)
    assert all(not trial_prime((p + 1) // 2) or (p + 1) // 2 == 2 for p in roots)
    padding = mersenne_padding()
    labels.append(padding)
    odd = prod(Fraction(p + 1, p) for p in labels)
    cost = sum(v_two(p + 1) for p in labels)
    for m in range(6, 11):
        certified = [52467391, 135384890359679, 131306304262912036378902619]
        if m <= 8:
            p = certified[m - 6]
            certify_pocklington(p)
            assert p % 4 == 3
            certificate = "Pocklington, base 2"
        else:
            p, h, k, base = proth_above(odd / (2 - odd))
            assert p > 5 and (p + 1) % 3 == 0
            assert p == k * 2 ** h + 1 and k < 2 ** h and k % 2
            certificate = f"Proth h={h} k={k} witness={base}"
        assert p not in labels
        labels.append(p)
        cost += v_two(p + 1)
        odd *= Fraction(p + 1, p)
        a = cost - 1
        full = odd * (1 + Fraction(1, 2 ** a))
        gap = 2 - full
        assert 0 < gap
        inter = 0
        while gap * 10 ** (inter + 1) < 1:
            inter += 1
        print("m", m, "a", a, "gap less than 10^-", inter,
              "new prime", p, certificate)


if __name__ == "__main__":
    main()
