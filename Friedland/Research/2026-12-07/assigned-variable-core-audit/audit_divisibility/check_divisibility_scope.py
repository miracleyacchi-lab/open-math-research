"""Exact regression for the independently proved scope/limitation statements.

This verifies arithmetic and two explicit rational tangent ranks. It does not
prove generic rank by extrapolation and imports none of the previous code.
"""

from fractions import Fraction
from math import gcd, lcm
import json


def rational_rank(rows):
    rows = [list(map(Fraction, row)) for row in rows]
    rank = 0
    for j in range(len(rows[0])):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        lead = rows[rank][j]
        rows[rank] = [v / lead for v in rows[rank]]
        for i in range(rank + 1, len(rows)):
            factor = rows[i][j]
            if factor:
                rows[i] = [v - factor * w for v, w in zip(rows[i], rows[rank])]
        rank += 1
        if rank == len(rows):
            break
    return rank


def tangent_rows(triples):
    rows = []
    for x, y, z in triples:
        for axis in range(3):
            for position in range(3):
                factors = [x, y, z]
                factors[axis] = [int(j == position) for j in range(3)]
                rows.append([
                    factors[0][i] * factors[1][j] * factors[2][k]
                    for i in range(3) for j in range(3) for k in range(3)
                ])
    return rows


def positive_degree(r, n, delta):
    common = gcd(r, n)
    assert delta % common == 0
    modulus = n // common
    if modulus == 1:
        return 1
    residue = (-delta // common) * pow(r // common, -1, modulus) % modulus
    return residue or modulus


def min_hessian_rank(a, b, r):
    low, high = 1, a - 1
    assert high * (a + b - 2 - high) >= r
    while low < high:
        middle = (low + high) // 2
        if middle * (a + b - 2 - middle) >= r:
            high = middle
        else:
            low = middle + 1
    return low


def main():
    basis = [[int(i == j) for j in range(3)] for i in range(3)]
    generic_witness = [(b, b, b) for b in basis]
    special_witness = [generic_witness[0], generic_witness[0], generic_witness[1]]
    full = rational_rank(tangent_rows(generic_witness))
    special = rational_rank(tangent_rows(special_witness))
    assert (full, special) == (21, 14)
    assert (27 - full) % 3 == 0
    assert (27 - special) % 3 != 0
    print(json.dumps({
        "rational_scope_controls": [
            {"shape": [3, 3, 3], "r": 3, "rank": full, "corank": 27 - full},
            {"shape": [3, 3, 3], "r": 3, "rank": special, "corank": 27 - special},
        ]
    }, sort_keys=True))

    checked_t = checked_candidates = checked_one_step = 0
    first = []
    for t in range(4, 10004):
        w, v = 6 * t - 5, 2 * t - 1
        a, m, r = 8 * t * t, v * w, t * t * w * w
        d = a + 2 * m - 2
        B = 6 * t * t * (t - 1)
        g = gcd(t * t, w)
        G = lcm(gcd(r, a), gcd(r, m))
        assert gcd(r, a) == t * t and gcd(r, m) == w
        assert G == t * t * w // g
        assert r * d == a * m * m
        assert B < r - a and B < r - m
        assert g == (25 if t % 25 == 5 else 5 if t % 5 == 0 else 1)
        checked_t += 1
        if t % 5:
            assert G - B == t * t
            continue
        assert B // G == g - 1
        H = lcm(gcd(r - 1, a), gcd(r - 1, m))
        assert H == (8 * v if t % 2 else v)
        nu = min_hessian_rank(a, m, r)
        assert nu <= 2 * t * t
        for j in range(1, g):
            delta = j * G
            da, dm = positive_degree(r, a, delta), positive_degree(r, m, delta)
            assert 1 <= da <= 8 <= 2 * m - 3
            assert 1 <= dm <= v <= a + m - 3
            assert (r * da + delta) % a == 0
            assert (r * dm + delta) % m == 0
            M = min(d - 2 * nu, d - 1 - (da + 2 * dm + 1) // 2)
            M0 = 28 * t * t - 32 * t + 8
            assert M >= M0
            upper = min(delta, M)
            mu = upper - ((upper - delta) % H)
            assert 1 <= mu <= min(delta, M) and (mu - delta) % H == 0
            assert r - m > delta >= mu
            assert delta <= mu * (mu + 1) // 2
            checked_candidates += 1
            checked_one_step += 1
            if t <= 10 and j == 1:
                first.append(dict(t=t, g=g, G=G, B=B, delta=delta,
                                  da=da, dm=dm, H=H, nu=nu, M=M, mu=mu))
    print(json.dumps({
        "family_arithmetic": checked_t,
        "single_count_positive_candidates_survive": checked_candidates,
        "one_step_positive_candidates_survive": checked_one_step,
        "examples": first,
        "claim_scope": "Exact arithmetic regression; no generic-rank inference from samples."
    }, sort_keys=True))


if __name__ == "__main__":
    main()
