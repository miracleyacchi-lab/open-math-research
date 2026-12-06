#!/usr/bin/env python3
"""Independent exact regressions for pure binary quotient forests.

Standard library only. No research checker is imported. The unbounded
mathematical statements are proved in leaf_return_independent.md; these
finite controls check arithmetic and actual intrinsic closures.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import permutations
from math import gcd, isqrt, prod
import json
from pathlib import Path


@lru_cache(None)
def factor(n):
    """Exact trial division, deliberately independent of prior checkers."""
    assert isinstance(n, int) and n >= 1
    out = []
    for d in (2, 3, 5):
        e = 0
        while n % d == 0:
            n //= d
            e += 1
        if e:
            out.append((d, e))
    d = 7
    while d * d <= n:
        if n % d:
            d += 2
            continue
        e = 0
        while n % d == 0:
            n //= d
            e += 1
        out.append((d, e))
        d += 2
    if n > 1:
        out.append((n, 1))
    return tuple(out)


def prime(n):
    return n >= 2 and factor(n) == ((n, 1),)


def closure(source):
    supplied = Counter(dict(factor(source)))
    roots = {p for p in supplied if p not in (2, 5)}
    todo = list(roots)
    nodes = set()
    rows = {}
    while todo:
        p = todo.pop()
        if p in nodes:
            continue
        nodes.add(p)
        row = dict(factor(p + 1))
        rows[p] = row
        supplied.update(row)
        todo.extend(q for q in row if q not in (2, 5))
    legal = all(supplied[p] == 1 for p in nodes)
    children = {p: sorted(q for q in rows[p] if q not in (2, 5)) for p in nodes}
    leaves = sorted(p for p in nodes if not children[p])
    H = sum(row.get(2, 0) for row in rows.values())
    W = dict(factor(source)).get(5, 0) + sum(row.get(5, 0) for row in rows.values())
    F = prod((Fraction(p + 1, p) for p in nodes), start=Fraction(1))
    if legal:
        assert source * F == (2 ** H) * (5 ** W)
    return {
        "source": source,
        "roots": sorted(roots),
        "nodes": sorted(nodes),
        "leaves": leaves,
        "children": children,
        "legal": legal,
        "H": H,
        "W": W,
        "F": [F.numerator, F.denominator],
    }


def rational_gap_controls():
    u0 = Fraction(45760, 36771) * Fraction(256, 243) * Fraction(64, 63) * Fraction(3072, 3071)
    assert u0 == Fraction(767725404160, 576249850323)
    assert u0 < Fraction(4, 3)
    three_path = Fraction(4, 3) * Fraction(12, 11) * Fraction(44, 43) * Fraction(602, 600)
    assert three_path == Fraction(112, 75)
    bound = three_path * u0
    assert bound == Fraction(2456721293312, 1234821107835) < 2
    for shorter in (Fraction(4, 3), Fraction(16, 11), Fraction(64, 43)):
        assert shorter < three_path
    excluded = {2: 85, 4: 171, 6: 257, 8: 343, 10: 429, 12: 515}
    assert all(43 * a - 1 == v for a, v in excluded.items())
    assert all(not prime(v) for a, v in excluded.items() if a != 6)
    assert dict(factor(258)) == {2: 1, 3: 1, 43: 1}
    e31 = Fraction(8192, 7791)
    assert Fraction(32, 31) * Fraction(992, 990) == Fraction(512, 495) < e31
    assert Fraction(64, 61) * Fraction(1952, 1950) == Fraction(1024, 975) < e31
    assert Fraction(512, 487) * Fraction(15584, 15582) == e31
    assert 247 == 13 * 19 and 973 == 7 * 139 and 3895 == 5 * 779
    e127 = Fraction(128, 127) * Fraction(16256, 16254)
    assert e127 == Fraction(8192, 8127)
    assert 253 == 11 * 23 and 1015 == 5 * 203 and 4063 == 17 * 239
    b4cap = e31 * e127 * Fraction(4096, 4095) * Fraction(49152, 49151)
    assert b4cap == Fraction(4503599627370496, 4248038789094555) < Fraction(256, 241)
    return {"u0": [u0.numerator, u0.denominator], "three_path": [112, 75],
            "pure_bound": [bound.numerator, bound.denominator],
            "b4cap": [b4cap.numerator, b4cap.denominator]}


def normalization_controls():
    count = 0
    for m in range(1, 25):
        for t in range(3, 32, 2):
            n = m * t
            q = ((1 << n) + 1) // ((1 << m) + 1)
            assert q * ((1 << m) + 1) == (1 << n) + 1
            d = n - m
            assert (1 << (d - 1)) < q < (1 << d)
            assert 1 < Fraction(1 << d, q) < 2
            assert Fraction(1 << (d - 1), q) < 1
            assert Fraction(1 << (d + 1), q) > 2
            assert Fraction(1 << d, q) == (1 + Fraction(1, 1 << m)) / (1 + Fraction(1, 1 << n))
            count += 1
    return count


def odd_base_controls():
    count = 0
    for m in range(3, 102, 2):
        x = 1 << m
        upper = 1 / (1 - Fraction(2, 3 * x))
        for t in range(3, 32, 2):
            target = (1 + Fraction(1, x)) / (1 + Fraction(1, x ** t))
            assert upper < target
            count += 1
    return count


def signed_half_controls():
    count = 0
    for t in range(7, 1002, 2):
        k = (t - 1) // 2
        minus = (1 << t) + 1 - (1 << (k + 1))
        plus = (1 << t) + 1 + (1 << (k + 1))
        assert minus * plus == (1 << (2 * t)) + 1
        assert gcd(minus, plus) == 1
        assert ((minus % 5 == 0) + (plus % 5 == 0)) == 1
        assert (1 << (t - 1)) < minus < (1 << t) < plus
        assert Fraction(minus, 5) > (1 << (t - 3))
        # Thus H(uncharged plus) >= t+1 and H(other) >= t-2
        # cannot fit the exact total 2t-2.
        assert (t + 1) + (t - 2) > 2 * t - 2
        fminus = Fraction(1 << t, minus)
        assert 1 < fminus < 2
        # A leaf exponent <= k is already too abundant.
        assert Fraction(1 << k, (1 << k) - 1) > fminus
        assert 2 * (k + 1) > t
        assert (minus % 5 != 0) == (k % 4 in (0, 3))
        count += 1
    return count


def minus_unary_controls():
    counts = Counter()
    modular_table = {4: 1, 8: 4, 12: 5, 16: 4}
    examples = []
    for k in range(3, 1001):
        if k % 4 not in (0, 3):
            continue
        x = 1 << k
        root = 2 * x * x - 2 * x + 1
        # First row and entire forced dyadic chain.
        q0 = x * x - x + 1
        assert root + 1 == 2 * q0
        for j in range(min(k, 7)):
            qj = (1 << (k - j)) * (x - 1) + 1
            assert qj % 2 == 1
            if j + 1 < k:
                qnext = (1 << (k - j - 1)) * (x - 1) + 1
                assert qj + 1 == 2 * qnext
        leaf = (1 << (k + 1)) - 1
        assert ((1 << 1) * (x - 1) + 1) == leaf
        if k % 2:
            d = (1 << ((k + 1) // 2)) - 1
            assert 1 < d < leaf and leaf % d == 0
            counts["odd_k_leaf_factor"] += 1
            continue
        assert k % 4 == 0
        if k % 5 == 0:
            y = 1 << (k // 5)
            d = y * y - y + 1
            assert 1 < d < q0 and q0 % d == 0
            counts["multiple_five_q0_factor"] += 1
            continue
        j = modular_table[k % 20]
        qj = (1 << (k - j)) * (x - 1) + 1
        assert 0 <= j <= 5 and j < k and qj > 11 and qj % 11 == 0
        assert all(((1 << (k - i)) * (x - 1) + 1) % 5 == 1 for i in range(j + 1))
        counts["mod_eleven_witness"] += 1
        if len(examples) < 4:
            examples.append({"k": k, "j": j, "qj": qj, "factor": 11})
    return {"counts": dict(counts), "examples": examples, "table": modular_table}


def actual_quotient_controls():
    out = []
    pure_pairs = []
    for m in (1, 2, 3, 4, 5, 6):
        for t in range(3, 20, 2):
            if m * t > 42:
                continue
            q, rem = divmod((1 << (m * t)) + 1, (1 << m) + 1)
            assert rem == 0
            f = closure(q)
            f["m"] = m
            f["t"] = t
            if f["legal"] and f["W"] == 0:
                F = Fraction(*f["F"])
                assert F < 2 and f["H"] == m * (t - 1)
                if m == 2:
                    assert t == 3 and f["nodes"] == [7, 13]
                if m % 2 == 1 and m >= 3:
                    raise AssertionError("Odd base obstruction violated")
                pure_pairs.append([m, t])
            out.append(f)
    assert [2, 3] in pure_pairs
    assert all(pair in [[1, 3], [1, 5], [1, 7], [2, 3]] for pair in pure_pairs)
    return {"count": len(out), "pure_pairs": pure_pairs, "records": out}


def charge_chain_controls(records):
    checked = 0
    multi_step = 0
    for rec in records:
        if not rec["legal"]:
            continue
        m, t, W = rec["m"], rec["t"], rec["W"]
        factors = tuple(p for p, e in factor(t) for _ in range(e))
        for order in sorted(set(permutations(factors))):
            current = m
            consumed = set()
            weights = []
            product = 1
            for q in order:
                inc, rem = divmod((1 << (current * q)) + 1, (1 << current) + 1)
                assert rem == 0
                incforest = closure(inc)
                assert incforest["legal"]
                incnodes = set(incforest["nodes"])
                assert not (consumed & incnodes)
                consumed |= incnodes
                weights.append(incforest["W"])
                product *= inc
                current *= q
            assert product == rec["source"]
            assert consumed == set(rec["nodes"])
            assert sum(weights) == W
            assert all(x or y for x, y in zip(weights, weights[1:]))
            assert len(factors) <= 2 * W + 1
            if m in (1, 2):
                assert len(factors) <= W + 1
            if (m >= 3 and m % 2) or (m >= 6 and m % 4 == 2):
                assert all(weights) and len(factors) <= W
            checked += 1
            multi_step += int(len(factors) >= 2)
    return {"legal_orderings": checked, "multi_step_orderings": multi_step,
            "note": "Finite controls do not instantiate all structural cases"}


def actual_source_controls():
    admitted = []
    high_dyadic_admitted = 0
    for a in range(1, 37):
        tree = closure((1 << a) + 1)
        if not tree["legal"]:
            continue
        X = tree["W"]
        b = a & -a
        u = a // b
        Omega = sum(e for p, e in factor(u))
        if b == 2:
            relative = closure(((1 << a) + 1) // 5)
            assert relative["legal"] and relative["W"] == X - 1
            assert Omega <= X
            if any(p != 3 for p, e in factor(u)):
                assert Omega <= X - 1
        if b >= 4:
            high_dyadic_admitted += 1
            baseline = closure((1 << b) + 1)
            assert baseline["legal"] and baseline["W"] >= 1
            relative = closure(((1 << a) + 1) // ((1 << b) + 1))
            assert relative["legal"] and relative["W"] == X - baseline["W"]
            assert Omega <= 2 * relative["W"]
            if len(factor(u)) >= 2:
                assert Omega <= relative["W"]
        admitted.append({"a": a, "b": b, "u": u, "X": X, "Omega_u": Omega})
    assert Fraction(512, 257) > Fraction(1180591620717411303424, 600933325557896522919)
    return {"sources_checked": 36, "admitted": admitted,
            "high_dyadic_admitted": high_dyadic_admitted,
            "note": "No high-dyadic source conclusion is inferred from an empty finite class"}


def main():
    actual = actual_quotient_controls()
    result = {
        "status": "PASS",
        "purpose": "Finite exact independent regressions, not a universal-search proof",
        "implementation": "Python standard library, exact trial division and Fraction; no other checker imported",
        "scope": "Local ordinary-admissible quotients; no H2 solution claim, no assumed F<2",
        "pure_gap": rational_gap_controls(),
        "normalization_controls": normalization_controls(),
        "odd_base_controls": odd_base_controls(),
        "signed_half_controls": signed_half_controls(),
        "minus_unary": minus_unary_controls(),
        "actual_quotients": actual,
        "charge_chains": charge_chain_controls(actual["records"]),
        "actual_sources": actual_source_controls(),
    }
    output = Path(__file__).with_suffix(".json")
    output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": result["status"], "normalizations": result["normalization_controls"],
                      "odd_base_controls": result["odd_base_controls"],
                      "signed_half_controls": result["signed_half_controls"],
                      "minus_unary_counts": result["minus_unary"]["counts"],
                      "actual_quotients": result["actual_quotients"]["count"],
                      "actual_pure_pairs": result["actual_quotients"]["pure_pairs"],
                      "charge_chains": result["charge_chains"],
                      "actual_sources": result["actual_sources"],
                      "output": str(output)}, indent=2))


if __name__ == "__main__":
    main()
