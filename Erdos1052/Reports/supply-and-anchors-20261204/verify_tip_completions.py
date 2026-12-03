"""Independent run search for any repeated exponent at 5. Requires SymPy."""
import argparse
from fractions import Fraction
from itertools import combinations
from math import prod

from sympy import isprime


def binary_target(exponent):
    return 2 - Fraction(2, 2**exponent + 1)


def five_valuation(n):
    v = 0
    while n % 5 == 0:
        v += 1
        n //= 5
    return v


def next_root_limit(ordinary, remaining, least_binary, minimum_five):
    # The final ordinary path product increases strictly at each insertion.
    if ordinary >= 2:
        return 0
    a = max(11, least_binary)
    while binary_target(a) <= ordinary:
        a += 1
    first = minimum_five
    while ordinary * (1 + Fraction(1, 5**first)) >= 2:
        first += 1
    best = None
    while True:
        e = first
        while ordinary * (1 + Fraction(1, 5**e)) >= binary_target(a):
            e += 1
        quotient = binary_target(a) / (ordinary * (1 + Fraction(1, 5**e)))
        best = quotient if best is None else min(quotient, best)
        if e == first:
            break
        a += 1
    # Bernoulli's inequality gives this looser ceiling without an r-th root.
    return int(1 + 2 * remaining * best / (best - 1)) + 1


def search(anchors, minimum_five, prune_last=False):
    terminals = eligible = 0
    hits = []

    def visit(remaining, previous, tips, labels, odd, weight_two, weight_five):
        nonlocal terminals, eligible
        if remaining == 0:
            terminals += 1
            binary_fives = 1 + five_valuation(weight_two) if weight_two % 4 == 2 else 0
            exponent = weight_five + binary_fives
            if exponent >= minimum_five:
                eligible += 1
                if odd * (1 + Fraction(1, 5**exponent)) == binary_target(weight_two):
                    hits.append((weight_two, exponent, tuple(sorted(labels))))
            return
        limit = next_root_limit(odd, remaining, weight_two + remaining, minimum_five)
        initial_fivepower = 1
        if prune_last and remaining == 1:
            # For L regular extensions Fermat gives L <= b-2; h <= log2(limit+1).
            # v5(a) <= log4(a) since 5 > 4. This intentionally loose majorant
            # is computed solely from bit lengths.
            max_a = weight_two + limit + (limit + 1).bit_length()
            log_four = (max_a.bit_length() - 1) // 2
            min_charge = max(0, minimum_five - weight_five - 1 - log_four)
            initial_fivepower = 5**min_charge
            if 2 * initial_fivepower > limit + 1:
                return
        for count in range(len(tips) + 1):
            for selected in combinations(tips, count):
                ordinary_part = prod(selected)
                available = tips.difference(selected)
                twopower = 2
                while ordinary_part * twopower <= limit + 1:
                    fivepower = initial_fivepower
                    while ordinary_part * twopower * fivepower <= limit + 1:
                        base = ordinary_part * twopower * fivepower - 1
                        # (base+1)/2 prime makes this singleton a regular extension.
                        regular = twopower == 2 and (
                            count == 0 and fivepower == 5 or count == 1 and fivepower == 1
                        )
                        if base > previous and not regular and base not in labels and isprime(base):
                            endpoint = base
                            path = set()
                            path_factor = Fraction(1)
                            while endpoint not in labels and isprime(endpoint):
                                path.add(endpoint)
                                path_factor *= Fraction(endpoint + 1, endpoint)
                                if odd * path_factor >= 2:
                                    break
                                new_two = weight_two + twopower.bit_length() - 1 + len(path) - 1
                                visit(
                                    remaining - 1, base, available | {endpoint}, labels | path,
                                    odd * path_factor, new_two, weight_five + five_valuation(fivepower),
                                )
                                endpoint = 2 * endpoint - 1
                        fivepower *= 5
                    twopower *= 2

    visit(anchors - 2, 5, {3}, {3, 5}, Fraction(4, 3), 2, 0)
    return terminals, eligible, hits


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("anchors", type=int, nargs="+")
    parser.add_argument("--minimum-five", type=int, default=2)
    parser.add_argument("--prune-last", action="store_true")
    args = parser.parse_args()
    for count in args.anchors:
        assert 2 <= count <= 74 and args.minimum_five >= 2
        print(count, *search(count, args.minimum_five, args.prune_last), flush=True)
