#!/usr/bin/env python3
"""Exact rational controls for the symbolic packet aggregation ceiling.

Synthetic arithmetic profiles are not assertions of actual prime forests.
The proof is in AGGREGATION.md; this finite regression is supplementary.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import isqrt, prod
import json


@lru_cache(None)
def ceil_rank_constant(d):
    z = d ** d
    r = isqrt(z)
    return r + (r * r < z)


def products(ps):
    return (prod((Fraction(p + 1, p) for p in ps), start=Fraction(1)),
            prod((Fraction(p - 1, p) for p in ps), start=Fraction(1)))


def cores(ps):
    for k in range(len(ps) + 1):
        yield from combinations(ps, k)


@lru_cache(None)
def best_alpha(ps, r):
    pplus, pminus = products(ps)
    best = Fraction(0)
    ds = divisors_from_factor({p: 1 for p in ps})
    active_sum = Fraction(0)
    for k, d in enumerate(ds, 1):
        active_sum += Fraction(1, d)
        dim = r + k
        alpha = Fraction(1, ceil_rank_constant(dim)) - (pplus - active_sum)
        best = max(best, alpha)
        if alpha > 0:
            # alpha <= pminus / ((r+1)^((r+1)/2)), with no float.
            assert alpha ** 2 * (r + 1) ** (r + 1) <= pminus ** 2
    return best


def factor(n):
    ans = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            n //= p
            ans[p] = ans.get(p, 0) + 1
        p += 1
    if n > 1:
        ans[n] = ans.get(n, 0) + 1
    return ans


def divisors_from_factor(f):
    ds = [1]
    for p, k in f.items():
        ds = [d * p ** j for d in ds for j in range(k + 1)]
    return sorted(ds)


def phi(n):
    ans = n
    for p in factor(n):
        ans = ans // p * (p - 1)
    return ans


def main():
    counts = {
        "radical_profiles": 0,
        "all_core_rank_controls": 0,
        "strong_coefficient_controls": 0,
        "positive_coefficients": 0,
        "source_profiles": 0,
        "exact_degree_sums": 0,
        "constant_mark_aggregates": 0,
        "mixed_mark_aggregates": 0,
        "common_scale_product_sums": 0,
        "common_scale_half_bounds": 0,
        "all_active_subset_profiles": 0,
        "all_active_subset_controls": 0,
        "noncore_active_subset_profiles": 0,
        "missing_prime_cost_controls": 0,
        "optimal_prefix_controls": 0,
    }
    ps0 = (3, 5, 7, 11, 13, 17, 19, 23)
    for k in range(6):
        for ps in combinations(ps0, k):
            counts["radical_profiles"] += 1
            pplus, pminus = products(ps)
            for core in cores(ps):
                x, y = products(core)
                tail = tuple(p for p in ps if p not in core)
                t, z = products(tail)
                assert x * t == pplus and y * z == pminus
                assert t + z >= 2
                for r in range(7):
                    dim = r + 2 ** len(core)
                    c = ceil_rank_constant(dim)
                    alpha = Fraction(1, c) - (pplus - x)
                    counts["all_core_rank_controls"] += 1
                    # Exact square version of C(dim)*y >= C(r+1).
                    assert dim ** dim * y ** 2 >= (r + 1) ** (r + 1)
                    if alpha > 0:
                        assert alpha ** 2 * (r + 1) ** (r + 1) <= pminus ** 2
                        counts["positive_coefficients"] += 1
                    counts["strong_coefficient_controls"] += 1

    # Exhaust all active sets containing1 in five fixed radical profiles,
    # including a 16-divisor radical. Composite divisors may be active while
    # their prime divisors are inactive; these are not restricted to cores.
    for ps in [(), (3,), (3,5), (3,5,7), (3,5,7,11)]:
        radical = prod(ps)
        phir = prod(p - 1 for p in ps)
        ds = divisors_from_factor({p: 1 for p in ps})
        total_num = sum(radical // d for d in ds)
        for mask in range(1 << (len(ds) - 1)):
            active = [1] + [d for i, d in enumerate(ds[1:]) if (mask >> i) & 1]
            k = len(active)
            active_primes = tuple(p for p in ps if p in active)
            missing_primes = tuple(p for p in ps if p not in active)
            frozen_num = total_num - sum(radical // d for d in active)
            sigma_num = sum(radical // p for p in missing_primes)
            assert frozen_num >= sigma_num
            assert len(active_primes) <= k - 1
            y_num, y_den = prod(p - 1 for p in active_primes), prod(active_primes)
            assert y_num * 2 ** (k - 1) >= y_den
            z_num, z_den = prod(p - 1 for p in missing_primes), prod(missing_primes)
            assert radical * (z_den - z_num) <= sigma_num * z_den
            counts["all_active_subset_profiles"] += 1
            counts["missing_prime_cost_controls"] += 1
            core_ds = divisors_from_factor({p:1 for p in active_primes})
            if active != core_ds:
                counts["noncore_active_subset_profiles"] += 1
            for r in range(3):
                dim = r + k
                c = ceil_rank_constant(dim)
                assert dim ** dim >= (r + 1) ** (r + 1) * 4 ** (k - 1)
                numerator = radical - c * frozen_num
                if numerator > 0:
                    assert numerator ** 2 * (r + 1) ** (r + 1) <= (phir * c) ** 2
                alpha = Fraction(numerator, c * radical)
                assert alpha <= best_alpha(ps, r)
                counts["all_active_subset_controls"] += 1
                counts["optimal_prefix_controls"] += 1

    for u in range(1, 2001, 2):
        f = factor(u)
        ds = divisors_from_factor(f)
        assert sum(phi(d) for d in ds) == u
        counts["exact_degree_sums"] += 1
        scales = sum(d // prod(factor(d)) for d in ds)
        product_formula = prod(1 + (p ** k - 1) // (p - 1) for p, k in f.items())
        assert scales == product_formula
        counts["common_scale_product_sums"] += 1
        assert 2 * (scales - 1) <= u - 1
        assert 2 * scales <= u + 1
        counts["common_scale_half_bounds"] += 2
        for b in (1, 2, 4, 16):
            n = b * u
            counts["source_profiles"] += 1
            for r in range(5):
                aggregate = sum((b * d * best_alpha(tuple(factor(d)), r) for d in ds), Fraction(0))
                assert aggregate ** 2 * (r + 1) ** (r + 1) <= n ** 2
                if r >= 1:
                    assert 2 * aggregate <= n
                counts["constant_mark_aggregates"] += 1
            mixed = Fraction(0)
            rmin = None
            for d in ds:
                ps = tuple(factor(d))
                r = 1 + len(ps) % 4
                rmin = r if rmin is None else min(rmin, r)
                mixed += b * d * best_alpha(ps, r)
            assert mixed ** 2 * (rmin + 1) ** (rmin + 1) <= n ** 2
            assert 2 * mixed <= n
            counts["mixed_mark_aggregates"] += 1

    sharpness = []
    for q in (3, 5, 7, 101, 1009, 10007):
        assert factor(q) == {q: 1}
        alpha = Fraction(1, 2) - Fraction(1, q)
        ratio = alpha / Fraction(q - 1, q)
        assert ratio == Fraction(q - 2, 2 * (q - 1))
        sharpness.append({"q": q, "coefficient": str(alpha), "degree_ratio": str(ratio)})

    output = {
        "status": "PASS",
        "method": "Python stdlib integers and fractions; no floating point",
        "counts": counts,
        "base_sharpness": "R=1, active={1}, r=1 gives alpha=1/2 exactly",
        "nonbase_sharpness_controls": sharpness,
        "limitations": [
            "Finite controls supplement the symbolic proof, not replace it.",
            "No synthetic exponent profile is asserted to be a prime forest or H2 solution.",
            "The scalar aggregation ceiling is not a proof that all combinations of rank inequalities and other arithmetic facts are ineffective.",
            "No absolute exponent bound and no Lean verification."
        ],
    }
    print(json.dumps(output, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
