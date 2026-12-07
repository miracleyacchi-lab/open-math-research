"""Exact arithmetic controls for the arbitrary-multiplier path obstruction.

This does not construct the infinite family, evaluate the analytic threshold,
or test H2. Only integer and Fraction arithmetic is used.
"""

from fractions import Fraction
from math import isqrt, prod
import json


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


seed = [3, 7, 11, 13, 17]
assert all(prime(p) for p in seed)
F = prod((Fraction(p + 1, p) for p in seed), start=Fraction(1))
x = F / (2 - F)
assert F == Fraction(4608, 2431)
assert x == Fraction(2304, 127)
assert x > max(seed)

warmup = []
for p in (19, 431):
    assert prime(p) and x < p < 2 * x and p > max(seed)
    F_new = F * Fraction(p + 1, p)
    x_new = F_new / (2 - F_new)
    assert F_new < 2
    assert x_new == x * (p + 1) / (p - x)
    assert x_new > 2 * x + 1 > p
    seed.append(p)
    warmup.append({"new_prime": p, "F": str(F_new), "x": str(x_new)})
    F, x = F_new, x_new

updates = 0
for numerator in range(2, 30):
    for denominator in range(1, numerator):
        F = Fraction(numerator, denominator)
        if not 1 < F < 2:
            continue
        x = F / (2 - F)
        for p in range(x.numerator // x.denominator + 1,
                       x.numerator // x.denominator + 20):
            if p <= x:
                continue
            F_new = F * Fraction(p + 1, p)
            assert F_new < 2
            assert F_new / (2 - F_new) == x * (p + 1) / (p - x)
            if p < 2 * x:
                assert F_new / (2 - F_new) > 2 * x + 1
            updates += 1

moduli = 0
for t in range(2, 100):
    x = t ** 22
    for q in range(1, t // 2 + 1):
        n = q * (t // q)
        assert 2 * n >= t and n <= t and n % q == 0
        assert x + 1 > n ** 21
        assert 1 + Fraction(2 * (x + 1), t) <= Fraction(4 * x, t)
        moduli += 1

# Rational powers in the proof are verified after raising to positive integer
# powers. None of these certificates uses a floating-point logarithm.
assert 45 ** 44 > 2 * 44 ** 44
assert 45 ** 220 > 32 * 44 ** 220
assert 45 ** 220 > 22 * 44 ** 220
Z = 4 ** 44
assert Z >= 4 ** 22
assert Z ** 5 > 12 ** 11
assert Z >= 6 ** 22

residuals = 0
for roots in ((3, 7), (7, 13), (7, 13, 19)):
    for i, p in enumerate(roots):
        B = prod(roots[j] for j in range(len(roots)) if j != i)
        for U in (2, 5, 7):
            V, C, M = 3, 11, 32
            z = U * prod(roots) - V * C * M
            for m in range(2, 20, 2):
                new_roots = list(roots)
                new_roots[i] = m * p - 1
                z_new = U * prod(new_roots) - V * C * M * m
                assert z_new == m * z - U * B
                residuals += 1

result = {
    "status": "exact controls passed",
    "scope": "proof identities and constants only; no infinite prime family generated; no H2 endpoint tested",
    "seed": {"primes": [3, 7, 11, 13, 17], "F": "4608/2431", "x": "2304/127"},
    "warmup_controls": warmup,
    "deficit_updates": updates,
    "enlarged_modulus_controls": moduli,
    "moving_cofactor_controls": residuals,
    "cycle_length": 220,
    "growth_exponent": "45/44",
    "certificates": ["45^44 > 2*44^44", "45^220 > 32*44^220", "(4^44)^5 > 12^11", "4^44 >= 6^22"],
}

if __name__ == "__main__":
    print(json.dumps(result, indent=2, ensure_ascii=False))
