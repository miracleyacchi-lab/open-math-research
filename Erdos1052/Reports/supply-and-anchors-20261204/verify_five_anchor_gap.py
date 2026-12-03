"""Exact largest four-path product below each target; no exponent cutoff."""
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod

from verify_four_anchor_gap import maximum_below, prime, prime_prefixes, target


@cache
def prefixes_with_factor(p):
    return tuple((run, Fraction(2 ** (len(run) - 1) * p, run[-1])) for run in prime_prefixes(p))


def min_exponent(p):
    predecessor = (p + 1) // 2
    return 2 if predecessor % 2 and prime(predecessor) else 1


def optimize(base, primes, target_value, best, witness):
    """Return the greater of the incumbent and all subcritical assignments.

    Remaining powers are considered in nondecreasing order. At a prefix
    that already reaches the incumbent, insert an actual subcritical trial
    completion above the prefix. This guarantees a finite power loop.
    """
    def visit(current, remaining, lower, assigned):
        nonlocal best, witness
        if current >= target_value:
            return
        if not remaining:
            if current > best:
                best, witness = current, assigned
            return
        count = len(remaining)
        if current >= best:
            trial = current
            choices = []
            for p in remaining:
                t = min_exponent(p)
                while p**t < lower or current * (1 + Fraction(1, p**t))**count >= target_value:
                    t += 1
                trial *= 1 + Fraction(1, p**t)
                choices.append((p, t))
            assert best < trial < target_value
            best, witness = trial, assigned + choices
        upper = current * prod(1 + Fraction(1, q**min_exponent(q)) for q in remaining)
        if upper <= best:
            return
        for p in remaining:
            rest = tuple(q for q in remaining if q != p)
            t = min_exponent(p)
            while p**t < lower:
                t += 1
            while current * (1 + Fraction(1, p**t))**count > best:
                visit(current * (1 + Fraction(1, p**t)), rest, p**t, assigned + [(p, t)])
                t += 1
    visit(base, primes, 1, [])
    return best, witness


def four_maximum(a, prime_list, three_maximum):
    target_value = target(a) if a else Fraction(2)
    floor = target_value - Fraction(1, 500000)
    assert floor > Fraction(2560, 1287)
    assert Fraction(8, 5) * Fraction(30, 28)**3 < floor
    assert Fraction(128, 65) * Fraction(272, 270)**2 < floor
    assert three_maximum * Fraction(130001, 129999) < floor
    best, winner, cases = floor, None, 0
    for b in prime_list:
        if b >= 29:
            break
        for c in prime_list:
            if c <= b:
                continue
            if c > 271:
                break
            for (pb, fb), (pc, fc) in product(prefixes_with_factor(b), prefixes_with_factor(c)):
                if set(pb).intersection(pc):
                    continue
                base = Fraction(8, 5) * fb * fc
                if base >= target_value:
                    continue
                prefix, _ = optimize(base, (b, c), target_value, 0, None)
                if prefix * Fraction(c+1, c-1) <= floor:
                    continue
                cutoff = 1 + 2 * prefix / (floor - prefix)
                for d in prime_list:
                    if d <= c:
                        continue
                    if d >= cutoff:
                        break
                    for pd, fd in prefixes_with_factor(d):
                        if set(pd).intersection(pb) or set(pd).intersection(pc):
                            continue
                        cases += 1
                        value, exponents = optimize(base * fd, (b, c, d), target_value, best, None)
                        if value > best:
                            best, winner = value, (pb, pc, pd, exponents)
    assert winner is not None and floor < best < target_value
    return best, winner, cases


def main():
    prime_list = [p for p in range(7, 130000, 2) if prime(p)]
    largest = 0
    for a in [*range(11, 27), None]:
        target_value = target(a) if a else Fraction(2)
        three_maximum = maximum_below(target_value if a in (11, 12, 13) else Fraction(2))[0]
        best, witness, cases = four_maximum(a, prime_list, three_maximum)
        fifth_cutoff = 1 + 2 * best / (target_value - best)
        largest = max(largest, fifth_cutoff)
        print(f'a={a} max={best} fifth_strictly_below={fifth_cutoff} geometries={cases} witness={witness}')
        if a is None:
            assert best == Fraction(314804224, 157402115)
    assert largest == 2148787887


if __name__ == '__main__':
    main()
