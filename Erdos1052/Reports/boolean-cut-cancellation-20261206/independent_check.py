"""Independent finite checks of Boolean-cube cancellation capacities.

This program does not import the forest/source audit or reproduce its fixtures.
It enumerates every cube subset in dimensions 1 through 4, then constructs
abstract cancellation factors from nested prime-power support sets. Finite
verification supplements the general proof and does not prove Erdős 1052.
"""

from itertools import combinations, product
from math import comb, gcd, prod
from pathlib import Path
import argparse
import hashlib
import json
import platform


def vertices(mask, nvertices):
    return tuple(v for v in range(nvertices) if (mask >> v) & 1)


def distance_at_least(mask, nvertices, threshold):
    """Direct pair comparison, including empty and singleton supports."""
    vv = vertices(mask, nvertices)
    return all((a ^ b).bit_count() >= threshold
               for a, b in combinations(vv, 2))


def subsets(mask):
    sub = mask
    while True:
        yield sub
        if sub == 0:
            break
        sub = (sub - 1) & mask


def check_all_codes(r):
    n = 1 << r
    independent = []
    good = {s: set() for s in range(1, r + 1)}
    best = {s: 0 for s in range(1, r + 1)}
    for mask in range(1 << n):
        vv = vertices(mask, n)
        size = len(vv)
        distances = [(a ^ b).bit_count()
                     for a, b in combinations(vv, 2)]
        minimum = min(distances) if distances else None
        if minimum is None or minimum >= 2:
            assert size <= n // 2
            independent.append(mask)
        for s in range(1, r + 1):
            if minimum is None or minimum >= 2 * s + 1:
                ball = sum(comb(r, j) for j in range(s + 1))
                capacity = n // ball
                assert size <= capacity
                good[s].add(mask)
                best[s] = max(best[s], size)
    report = {
        "dimension": r,
        "cube_vertices": n,
        "subsets_checked": 1 << n,
        "adjacency_free_subsets": len(independent),
        "largest_adjacency_free_size": max(m.bit_count() for m in independent),
        "radii": [
            {"radius": s,
             "ball_size": sum(comb(r, j) for j in range(s + 1)),
             "sphere_capacity": n // sum(comb(r, j) for j in range(s + 1)),
             "admissible_subsets": len(good[s]),
             "largest_admissible_size": best[s]}
            for s in range(1, r + 1)
        ],
    }
    return report, independent, good


def check_all_nested_two_levels(r, independent, good):
    """All nested supports of a prime and its square, not random samples."""
    n = 1 << r
    counts = {"nested_pairs": 0, "capacity_cases": 0,
              "nontrivial_products": 0, "strict_matching_bound_improvements": 0}
    for s in range(1, r + 1):
        ball = sum(comb(r, j) for j in range(s + 1))
        q = n // ball
        for first in independent:
            for second in subsets(first):
                counts["nested_pairs"] += 1
                factors = [3 ** (((first >> v) & 1) + ((second >> v) & 1))
                           for v in range(n)]
                actual_product = prod(factors)
                for threshold in range(3):
                    if threshold == 0 and first not in good[s]:
                        continue
                    if threshold <= 1 and second not in good[s]:
                        continue
                    terminal = 9
                    exceptional = gcd(terminal, 3 ** threshold)
                    upper = terminal ** q * exceptional ** (n // 2 - q)
                    assert upper % actual_product == 0
                    counts["capacity_cases"] += 1
                    counts["nontrivial_products"] += actual_product > 1
                    counts["strict_matching_bound_improvements"] += (
                        upper < terminal ** (n // 2))
    return counts


def remove_one(mask, selector):
    vv = vertices(mask, mask.bit_length())
    if not vv:
        return mask
    return mask & ~(1 << vv[selector % len(vv)])


def check_mixed_prime_powers(r, independent, good):
    """Deterministic multi-prime cases with distinct nested level chains."""
    n = 1 << r
    primes = (3, 7, 11)
    exponents = (3, 2, 4)
    terminal = prod(p ** e for p, e in zip(primes, exponents))
    counts = {"arrays": 0, "checked_prime_power_levels": 0,
              "strict_matching_bound_improvements": 0,
              "nontrivial_exceptional_factors": 0,
              "arrays_with_multiple_nontrivial_vertices": 0}
    for s in range(1, r + 1):
        ball = sum(comb(r, j) for j in range(s + 1))
        q = n // ball
        compatible = [(first, second)
                      for first in independent
                      for second in subsets(first) if second in good[s]]
        for thresholds in product(*(range(e + 2) for e in exponents)):
            for seed in range(8):
                factors = [1] * n
                denominator = prod(p ** d for p, d in zip(primes, thresholds))
                for index, (p, exponent, threshold) in enumerate(
                        zip(primes, exponents, thresholds)):
                    choice = (seed * 137 + threshold * 29 + index * 71
                              + sum((j + 1) * v for j, v in enumerate(thresholds)))
                    first, high = compatible[choice % len(compatible)]
                    current = first
                    for level in range(1, exponent + 1):
                        if level > threshold:
                            current &= high
                        if (seed + index + level) % 3 == 0:
                            current = remove_one(current, seed + level)
                        for vertex in vertices(current, n):
                            factors[vertex] *= p
                # Recover every support from the actual constructed integers.
                # No use of the construction's support masks in this check.
                for p, exponent, threshold in zip(primes, exponents, thresholds):
                    previous = (1 << n) - 1
                    for level in range(1, exponent + 1):
                        modulus = p ** level
                        recovered = sum(1 << v for v, value in enumerate(factors)
                                        if value % modulus == 0)
                        assert recovered & ~previous == 0
                        assert distance_at_least(recovered, n, 2)
                        if level > threshold:
                            assert distance_at_least(recovered, n, 2 * s + 1)
                        previous = recovered
                        counts["checked_prime_power_levels"] += 1
                assert all(terminal % value == 0 for value in factors)
                for v in range(n):
                    for coordinate in range(r):
                        assert gcd(factors[v], factors[v ^ (1 << coordinate)]) == 1
                exceptional = gcd(terminal, denominator)
                upper = terminal ** q * exceptional ** (n // 2 - q)
                assert upper % prod(factors) == 0
                counts["arrays"] += 1
                counts["strict_matching_bound_improvements"] += (
                    upper < terminal ** (n // 2))
                counts["nontrivial_exceptional_factors"] += exceptional > 1
                counts["arrays_with_multiple_nontrivial_vertices"] += (
                    sum(value > 1 for value in factors) >= 2)
    return counts


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).with_suffix(".json"))
    args = parser.parse_args()
    reports = []
    for r in range(1, 5):
        report, independent, good = check_all_codes(r)
        report["nested_two_level_checks"] = check_all_nested_two_levels(
            r, independent, good)
        report["mixed_prime_power_checks"] = check_mixed_prime_powers(
            r, independent, good)
        reports.append(report)
    totals = {
        "cube_subsets": sum(row["subsets_checked"] for row in reports),
        "radius_subset_checks": sum(row["dimension"] * row["subsets_checked"]
                                    for row in reports),
        "nested_capacity_cases": sum(row["nested_two_level_checks"]["capacity_cases"]
                                     for row in reports),
        "mixed_prime_power_arrays": sum(row["mixed_prime_power_checks"]["arrays"]
                                        for row in reports),
    }
    result = {
        "status": "PASS",
        "scope": "Independent exhaustive cube subset checks for r=1..4; "
                 "exhaustive nested two-level supports; deterministic abstract "
                 "mixed prime-power supports. No imports from source/forest audit. "
                 "Not a universal proof or H2 solutions.",
        "python_version": platform.python_version(),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "totals": totals,
        "dimensions": reports,
    }
    encoded = json.dumps(result, indent=2, sort_keys=True) + "\n"
    args.output.write_text(encoded, encoding="utf-8")
    print(encoded, end="")


if __name__ == "__main__":
    main()
