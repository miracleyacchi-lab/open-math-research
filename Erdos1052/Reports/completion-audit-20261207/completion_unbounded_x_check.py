#!/usr/bin/env python3
"""Exact audit of scalar identities, not a search for unitary perfect numbers.

No source factorization or E-support at the large formal exponents is asserted.
The infinite statements are proved in completion_unbounded_x.md; this file
replays finite algebraic controls and the known E(18,4) core independently.
Uses only Python's standard library. Does not import another audit program.
"""

from fractions import Fraction
from hashlib import sha256
from math import prod, lcm
from pathlib import Path
import json


def factors(n):
    ans = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            ans[d] = ans.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        ans[n] = ans.get(n, 0) + 1
    return ans


def valuation(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def forest(rows):
    all_labels = set(rows)
    suppliers = {}
    hh = ww = 0
    f = Fraction(1)
    for p in sorted(rows):
        assert factors(p) == {p: 1}
        ff = factors(p + 1)
        hh += ff.pop(2, 0)
        ww += ff.pop(5, 0)
        for q, v in ff.items():
            assert v == 1 and q in all_labels and q not in suppliers
            suppliers[q] = p
        f *= Fraction(p + 1, p)
    return {
        'labels': sorted(all_labels),
        'roots': sorted(all_labels - set(suppliers)),
        'H': hh, 'W': ww, 'F': f,
        'supplier_edges': sorted((p, q) for q, p in suppliers.items()),
    }


def frac(f):
    return {'numerator': f.numerator, 'denominator': f.denominator}


def order_mod_prime_square(base, p):
    assert factors(p) == {p: 1} and p not in (2, 5)
    n = p*(p-1)
    for q in factors(n):
        while n % q == 0 and pow(base, n//q, p*p) == 1:
            n //= q
    assert pow(base, n, p*p) == 1
    return n


def literal_h2_exponent_filters(a, e):
    ds = (5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38)
    rs = (2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32)
    return (
        e >= 41 and (e % 2 == 0 or e % 6 == 1)
        and all(e % (2*d) != d for d in ds)
        and a % 6 not in (3, 5) and a % 10 != 5 and a % 14 != 7
        and all(a % (1 << (r + 1)) != (1 << r) for r in rs)
        and e % 8 != 0 and all(e % ell for ell in (11497, 18013, 11071))
    )


def main():
    d2 = forest((3, 7, 11, 13, 19, 37, 109))
    d5 = forest((79, 157, 313))
    assert set(d2['labels']).isdisjoint(d5['labels'])
    assert d2['roots'] == [13, 37, 109] and d5['roots'] == [313]
    assert 2**18 + 1 == 5 * prod(d2['roots'])
    assert 5**4 + 1 == 2 * prod(d5['roots'])
    allp = d2['labels'] + d5['labels']
    assert (2**18+1)*(5**4+1)*prod(p+1 for p in allp) == 2**19 * 5**4 * prod(allp)
    assert (d2['H'], d2['W'], d5['H'], d5['W']) == (12, 2, 6, 1)
    assert d2['F'] == Fraction(102400, 52429)
    assert d5['F'] == Fraction(320, 313)
    assert d2['F'] * d5['F'] == Fraction(32768000, 16410277) < 2

    # Any finite set of direct-source congruences can be preserved. The test
    # alphabet here consists of the known core and the recovered forbidden 41.
    ds = (5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38)
    source_test_primes = sorted(set(allp) | {41})
    periods = [36, 8, 20, 6, 10, 14, 11497, 18013, 11071] + [2*d for d in ds]
    source_orders = []
    for p in source_test_primes:
        o2, o5 = order_mod_prime_square(2, p), order_mod_prime_square(5, p)
        periods.extend((o2, o5))
        source_orders.append({'prime': p, 'order2_mod_p_squared': o2, 'order5_mod_p_squared': o5})
    period = lcm(*periods)
    phase_points = []
    phase_examples = []
    power5 = 1
    for x in range(1, 2049):
        power5 *= 5
        y = power5.bit_length() - 1
        assert (1 << y) < power5 < (1 << (y+1))
        a, e = 18 + period*x, 4 + period*x
        assert a % 18 == 0 and e % 4 == 0
        assert (a//18) % 2 == 1 and (e//4) % 2 == 1
        assert literal_h2_exponent_filters(a, e)
        assert valuation(a, 2) == 1 and valuation(e, 2) == 2
        assert a % 20 != 10 and valuation(a//2, 5) == 0
        for p in source_test_primes:
            assert pow(2, a, p*p) == pow(2, 18, p*p)
            assert pow(5, e, p*p) == pow(5, 4, p*p)
        assert a >= y+1 and e >= x+1
        # Exact two-hub columns and Laplacian; no logarithmic arithmetic used.
        matrix = [[a-y, x], [y+1, e-x]]
        lap = [[y+1, -x], [-(y+1), x]]
        assert matrix[0][0] + matrix[1][0] == a+1
        assert matrix[0][1] + matrix[1][1] == e
        assert all(c > 0 for row in matrix for c in row)
        assert lap[0][0]*lap[1][1] - lap[0][1]*lap[1][0] == 0
        assert lap[1][1] == x
        assert power5 < (1 << (y+1)) < 2*power5
        # Open phase interval needed for preserving the two fixed core products.
        if (power5*52429 > (1 << y)*102400
                and (1 << (y+1))*313 > power5*320):
            assert a-y >= 17 and 2**17 > 102400
            assert e-x >= 4 and 5**4 > 320
            phase_points.append(x)
            phase_examples.append({
                'X': x, 'Y': y, 'a': a, 'e': e,
                'a_minus_Y': a-y, 'e_minus_X': e-x,
                'core_abundance_strictly_below_formal_targets': True,
                'full_sources_factored': False,
                'large_exponent_E_support_constructed': False,
            })
    assert phase_points == [3, 149, 792, 1435]

    # A small grid checks the two scalar normalized abundances directly.
    small_profile_count = 0
    for x in range(1, 33):
        yy = (5**x).bit_length() - 1
        for aa in (yy+1, yy+2, 3*x+10):
            for ee in (x+1, x+2, 4*x+3):
                t = Fraction(5**x, 2**yy)
                f2 = t / (1 + Fraction(1, 2**aa))
                f5 = (2/t) / (1 + Fraction(1, 5**ee))
                assert 1 < f2 < 2 and 1 < f5 < 2
                assert f2*f5 == Fraction(2, 1) / ((1+Fraction(1,2**aa))*(1+Fraction(1,5**ee)))
                small_profile_count += 1

    for d in (d2, d5):
        d['F'] = frac(d['F'])
    result = {
        'status': 'PASS',
        'scope': 'Exact identity controls and scalar profiles only; no large E-support or H2 counterexample.',
        'independent_stdlib_program': True,
        'source_main': 'ec566b34c935bbeb849c31239d39ec2ebd814e8f',
        'known_E_control': {'a': 18, 'e': 4, 'outside_H2': True, 'D2': d2, 'D5': d5},
        'known_core_product': frac(Fraction(32768000,16410277)),
        'known_core_gap_below_two': frac(Fraction(52554,16410277)),
        'scalar_grid_profiles': small_profile_count,
        'large_formal_profile_filter_checks': 2048,
        'fixed_period': period,
        'source_congruence_test_primes': source_test_primes,
        'source_orders': source_orders,
        'exact_modular_source_congruence_checks': 2*len(source_test_primes)*2048,
        'phase_test_X_range': [1,2048],
        'nonempty_phase_count': len(phase_points),
        'phase_points': phase_points,
        'phase_examples': phase_examples,
        'infinite_density_claim_proved_in_note_not_inferred_from_search': True,
        'no_large_source_factorizations_performed': True,
        'H2_E_supports_produced': 0,
        'uniform_bound_on_X_or_a_proved': False,
        'program_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
