"""Exact controls for the displayed cut identity, not an H2 search or proof."""
from fractions import Fraction
from itertools import combinations
import json
from math import prod


def factors(n):
    result = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        result[n] = result.get(n, 0) + 1
    return result


def forest(source):
    roots = set(factors(source)) - {2, 5}
    todo = list(roots)
    rows = {}
    while todo:
        p = todo.pop()
        if p in rows:
            continue
        row = factors(p + 1)
        children = set(row) - {2, 5}
        assert all(row[q] == 1 and q < p for q in children)
        rows[p] = (row.get(2, 0), row.get(5, 0), children)
        todo.extend(children)
    supplied = list(roots) + [q for row in rows.values() for q in row[2]]
    assert len(supplied) == len(set(supplied)) == len(rows)
    return rows, roots


def abundance(values):
    return prod((Fraction(p + 1, p) for p in values), start=Fraction(1))


def main():
    count_cuts = count_root_cuts = count_singleton_roots = 0
    controls = []
    for a, e in [(2, 1), (6, 1), (18, 4)]:
        binary, binary_roots = forest(2 ** a + 1)
        five, _ = forest(5 ** e + 1)
        assert set(binary).isdisjoint(five)
        P = set(binary) | set(five)
        N = 2 ** a + 1
        assert N * (5 ** e + 1) * prod(p + 1 for p in P) == 2 ** (a + 1) * 5 ** e * prod(P)
        Y = sum(row[0] for row in five.values())
        X = e - sum(row[1] for row in five.values())
        vertices = sorted(binary)
        local_cuts = 0
        for size in range(len(vertices) + 1):
            for chosen in combinations(vertices, size):
                S = set(chosen)
                if any(not binary[p][2] <= S for p in S):
                    continue
                U = set(vertices) - S
                roots = S - {q for p in S for q in binary[p][2]}
                H = sum(binary[p][0] for p in S)
                W = sum(binary[p][1] for p in S)
                HU = sum(binary[p][0] for p in U)
                delta = 5 ** (X - W) * prod(roots) - 2 ** (Y + H)
                assert delta > 0 and delta % 2 == 1
                assert delta == (N * abundance(U) - 2 ** a) / 2 ** HU
                assert (N * abundance(U)).denominator == 1
                if U:
                    assert delta > 2 ** (a - HU) * sum(Fraction(1, p) for p in U)
                if U <= binary_roots:
                    assert HU == len(U)
                    assert delta == Fraction(1, 2 ** len(U)) * (1 + N * (abundance(U) - 1))
                    count_root_cuts += 1
                    if len(U) == 1:
                        p = next(iter(U))
                        assert delta == Fraction(1 + N // p, 2)
                        count_singleton_roots += 1
                local_cuts += 1
        count_cuts += local_cuts
        controls.append({'a': a, 'e': e, 'ordinary_primes': len(P), 'binary_vertices': len(vertices), 'closed_cuts': local_cuts, 'X': X, 'Y': Y})

    for j in range(81):
        R = (2 ** (20 * j + 2) + 1) // 5
        assert R * 5 == 2 ** (20 * j + 2) + 1
        assert R % 2 and R % 5
        value = Fraction(2 ** (20 * j), R)
        assert value.numerator % 5 and value.denominator % 5
        assert value == Fraction(5, 4 + Fraction(1, 2 ** (20 * j)))
        assert 0 < Fraction(5, 4) - value == Fraction(5, 4 * (4 * 2 ** (20 * j) + 1))

    print(json.dumps({
        'status': 'PASS', 'actual_exact_E_controls': controls,
        'closed_cuts': count_cuts, 'source_root_cuts': count_root_cuts,
        'single_final_roots': count_singleton_roots, 'real_valuation_controls': 81,
        'scope': 'All three exact-E controls have e<41 and are outside H2. Finite identity checks do not prove general finiteness. The valuation sequence has no claimed genuine-prime forest completion.'
    }, indent=2))


if __name__ == '__main__':
    main()
