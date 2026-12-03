"""Enumerate actual unitary perfect numbers with bounded prime support.

python verify_networks.py --limit 457 --anchors 3
python verify_networks.py --limit 20000 --anchors 7
"""
import argparse
from collections import Counter
from functools import lru_cache
from math import isqrt, prod


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def longest_run(anchor):
    labels = [anchor]
    while is_prime(2 * labels[-1] - 1):
        labels.append(2 * labels[-1] - 1)
    return labels


def enumerate_networks(limit, max_anchors):
    primes = [p for p in range(2, limit + 1) if is_prime(p)]

    def small_factors(n):
        factors = {}
        for p in primes:
            if p * p > n:
                break
            while n % p == 0:
                n //= p
                factors[p] = factors.get(p, 0) + 1
        if n > 1:
            factors[n] = 1
        return factors

    @lru_cache(None)
    def odd_divisors(n):
        while n % 2 == 0:
            n //= 2
        divisors = [1]
        for p, e in small_factors(n).items():
            divisors = [d * p ** i for d in divisors for i in range(e + 1)]
        return divisors

    group_data = [(q, small_factors(q - 1)) for q in primes if q > 2]

    @lru_cache(None)
    def choices(p):
        by_half_order = {}
        for q, order_primes in group_data:
            if q == p:
                continue
            order = q - 1
            for r in order_primes:
                while order % r == 0 and pow(p, order // r, q) == 1:
                    order //= r
            if order % 2:
                continue
            d = order // 2
            v, modulus = 1, q * q
            while pow(p, d, modulus) == modulus - 1:
                v, modulus = v + 1, modulus * q
            by_half_order.setdefault(d, []).append((q, v))

        # For t>1 Zsigmondy supplies a primitive divisor of p^(2t)-1,
        # except at p=2,t=3 (where 2^3+1=9).
        exceptions = {1, 3} if p == 2 else {1}
        admissible = []
        for t in sorted(set(by_half_order) | exceptions):
            factors = {}
            if p % 2:
                h = 1 if t % 2 == 0 else ((p + 1) & -(p + 1)).bit_length() - 1
                factors[2] = h
            for k in odd_divisors(t):
                for q, initial_v in by_half_order.get(t // k, []):
                    quotient, v = k, initial_v
                    while quotient % q == 0:
                        quotient //= q
                        v += 1
                    factors[q] = v
            smooth_part = prod(q ** v for q, v in factors.items())
            # p^t >= 2^(t floor(log_2 p)). Avoid constructing it when
            # the entire smooth part is already smaller than this bound.
            if smooth_part.bit_length() <= t * (p.bit_length() - 1):
                continue
            if smooth_part == p ** t + 1:
                admissible.append((t, factors))
        return admissible

    entries = Counter()
    closed = Counter()
    solutions = []

    def visit(assigned, incoming, m):
        entries[m] += 1
        if m > max_anchors:
            return
        if any(incoming[p] > e + int(p == 2) for p, e in assigned.items()):
            return
        unassigned = incoming.keys() - assigned.keys()
        if not unassigned:
            closed[m] += 1
            if all(incoming[p] == e + int(p == 2) for p, e in assigned.items()):
                n = prod(p ** e for p, e in assigned.items())
                assert prod(p ** e + 1 for p, e in assigned.items()) == 2 * n
                solutions.append((n, m, sorted(assigned.items())))
            return
        p = max(unassigned)
        for exponent, supplied in choices(p):
            if exponent < incoming[p]:
                continue
            half = (p + 1) // 2
            anchor = exponent > 1 or half == 2 or not is_prime(half)
            totals = incoming.copy()
            totals.update(supplied)
            visit({**assigned, p: exponent}, totals, m + int(anchor))

    for a, supplied in choices(2):
        visit({2: a}, Counter(supplied), 0)
    print("admissible binary exponents", [a for a, _ in choices(2)])
    print("entered by assigned anchor count", sorted(entries.items()))
    print("closed and within capacity", sorted(closed.items()))
    for n, m, factors in sorted(solutions):
        print("solution", n, "anchors", m, "blocks", factors)
    return [(n, m) for n, m, _ in sorted(solutions)]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=457)
    parser.add_argument("--anchors", type=int, default=3)
    args = parser.parse_args()
    assert args.limit >= 3 and args.anchors >= 0
    run_max = max((longest_run(p)[-1], p) for p in range(3, 259) if is_prime(p))
    assert run_max == (457, 229)
    print("maximum reachable label from an odd prime anchor below 259", run_max)
    enumerate_networks(args.limit, args.anchors)
