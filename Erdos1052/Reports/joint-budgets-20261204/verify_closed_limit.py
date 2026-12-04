"""Compute independent examples of the tunable odd-source closed construction."""
from decimal import Decimal, localcontext
from math import isqrt


def prime_flags(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[0:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = bytes(1 + (limit - p*p)//p)
    return flags


def balanced_product(items):
    while len(items) > 1:
        pairs = [a*b for a, b in zip(items[::2], items[1::2])]
        if len(items) % 2:
            pairs.append(items[-1])
        items = pairs
    return items[0] if items else 1


def blocks(primes, x):
    values = []
    for p in primes:
        u = p
        while u * p <= x:
            u *= p
        values.append(u)
    return values


def product_pair(values):
    return balanced_product([u+1 for u in values]), balanced_product(values)


def adequate(numerator, denominator, b):
    difference = 2*denominator - numerator
    return difference > 0 and b * difference**2 >= 100 * denominator**2


def example(b):
    flags = prime_flags(b)
    primes = [p for p in range(3, b + 1, 2) if flags[p]]
    def fits(x):
        return adequate(*product_pair(blocks(primes, x)), b)
    lo, hi = b//2, 2*b - 1
    assert not fits(lo) and fits(hi)
    while hi - lo > 1:
        mid = (lo + hi)//2
        if fits(mid):
            hi = mid
        else:
            lo = mid
    values = blocks(primes, hi)
    h = sum(((u+1) & -(u+1)).bit_length() - 1 for u in values)
    rank = sum(u != p or (p+1)//2 == 2 or not flags[(p+1)//2]
               for p, u in zip(primes, values))
    numerator, denominator = product_pair(values)
    a = h-1
    full_difference = (2*denominator - numerator) * 2**a - numerator
    full_denominator = denominator * 2**a
    assert full_difference > 0
    with localcontext() as context:
        context.prec = 10
        decimal_gap = Decimal(full_difference) / Decimal(full_denominator)
    return hi, rank, a, decimal_gap


if __name__ == "__main__":
    for b in (10000, 40000, 100000):
        print("B, cutoff, anchors, binary exponent, full deficiency", b, *example(b))
