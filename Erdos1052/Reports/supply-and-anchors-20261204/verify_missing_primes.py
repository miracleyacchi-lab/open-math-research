"""Unrestricted lower bounds on anchor counts for forbidden odd primes."""
from fractions import Fraction as F

from verify_three_runs import prefixes, prime, valid_anchor


def bound_missing(missing, cutoff=20000):
    tail = F(cutoff + 1, cutoff - 1)
    above = []
    for b in range(3, cutoff + 1, 2):
        if b in missing or not prime(b):
            continue
        t = 1
        while not valid_anchor(b, t) or any(pow(b, t, r) == r - 1 for r in missing):
            t += 1
        path = (b,)
        for possible in prefixes(b):
            if possible[-1] in missing:
                break
            path = possible
        l = len(path) - 1
        weight = (1 + F(1, b ** t)) * 2 ** l * F(b, path[-1])
        if weight > tail:
            above.append(weight)
    above.sort(reverse=True)
    target = F(4096, 2049)
    count, value = 0, F(1)
    while value < target:
        value *= above[count] if count < len(above) else tail
        count += 1
    return count, len(above)


if __name__ == "__main__":
    for missing in [(3,), (5,), (7,), (3, 5), (3, 7), (5, 7), (3, 5, 7)]:
        count, above_tail = bound_missing(missing)
        print("missing", missing, "minimum anchors", count, "weights above tail", above_tail)
