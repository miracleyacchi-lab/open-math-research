#!/usr/bin/env python3
"""Exact controls, not a finite proof of signed-source antichain or H2."""
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path


def factor(n):
    assert isinstance(n, int) and n >= 1
    out = {}
    q = 2
    while q * q <= n:
        while n % q == 0:
            out[q] = out.get(q, 0) + 1
            n //= q
        q = 3 if q == 2 else q + 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def prime(p):
    return p >= 2 and factor(p) == {p: 1}


def closure(source):
    sf = factor(source)
    todo = [q for q in sf if q not in (2, 5)]
    rows = {}
    while todo:
        p = todo.pop()
        if p in rows:
            continue
        assert prime(p)
        f = factor(p + 1)
        rows[p] = f
        todo.extend(q for q in f if q not in (2, 5))
    for q in rows:
        assert sf.get(q, 0) + sum(r.get(q, 0) for r in rows.values()) == 1
    roots = sorted(q for q in sf if q not in (2, 5))
    H = sum(f.get(2, 0) for f in rows.values())
    W = sf.get(5, 0) + sum(f.get(5, 0) for f in rows.values())
    F = Fraction(1)
    for p in rows:
        F *= Fraction(p + 1, p)
    assert source * F == 2**H * 5**W
    return {
        "source": source,
        "roots": roots,
        "rows": {str(p): rows[p] for p in sorted(rows)},
        "H": H,
        "W": W,
        "charged_labels": sorted(p for p, f in rows.items() if f.get(5, 0)),
        "root_own_w": {str(p): rows[p].get(5, 0) for p in roots},
        "F": [F.numerator, F.denominator],
    }


def order_two(p):
    assert prime(p) and p > 2
    order = p - 1
    for q in factor(order):
        while order % q == 0 and pow(2, order // q, p) == 1:
            order //= q
    assert pow(2, order, p) == 1
    assert all(pow(2, order // q, p) != 1 for q in factor(order))
    return order


def gcd(x, y):
    while y:
        x, y = y, x % y
    return x


def main():
    n_identity = n_bound = n_normalized = 0
    for s in range(1, 514, 2):
        a = 2 * s
        plus = 2**s + 2**((s + 1) // 2) + 1
        minus = 2**s - 2**((s + 1) // 2) + 1
        assert plus * minus == 2**a + 1
        assert gcd(plus, minus) == 1
        n_identity += 1
        if s >= 3:
            assert plus < 2 * 2**s
            n_bound += 1
        m = (s - 1) // 2
        f = Fraction(2**s, plus)
        assert f == 1 / (1 + Fraction(1, 2**m) + Fraction(1, 2**s))
        assert f >= 1 - Fraction(1, 2**m) - Fraction(1, 2**s)
        n_normalized += 1

    sources = []
    for a in (2, 6, 18, 22):
        c = closure(2**a + 1)
        R = 2**(a // 2) + 2**((a + 2) // 4) + 1
        assert all(p <= R for p in map(int, c["rows"]))
        c["a"] = a
        c["signed_root_bound"] = R
        sources.append(c)
    a22 = sources[-1]
    assert a22["roots"] == [397, 2113]
    assert a22["charged_labels"] == [19, 199]
    assert a22["H"] == 13 and a22["W"] == 4
    assert all(w == 0 for w in a22["root_own_w"].values())

    components = []
    for p, expected in ((37, 36), (622477, 622476)):
        c = closure(p)
        assert c["charged_labels"] == [19] and c["W"] == 1
        assert c["root_own_w"][str(p)] == 0
        o = order_two(p)
        assert o == expected and o % 2 == 0
        assert pow(2, o // 2, p) == p - 1
        c["order_two"] = o
        c["half_order"] = o // 2
        c["full_plus_power_source_admissibility_checked"] = False
        components.append(c)

    out = {
        "status": "PASS",
        "proof_scope": "exact identities and finite source/component controls only",
        "general_antichain_theorem_computationally_proved": False,
        "H2_solved": False,
        "lean_verified": False,
        "counts": {
            "signed_factor_and_coprimality_controls": n_identity,
            "strict_square_root_envelope_controls": n_bound,
            "normalized_loss_lower_bound_controls": n_normalized,
            "ordinary_admissible_binary_source_controls": len(sources),
            "fixed_charged_label_component_controls": len(components),
            "genuine_E_pairs_in_large_signed_antichain_domain": 0,
            "H2_witnesses": 0,
        },
        "binary_source_controls": sources,
        "fixed_charged_label_components": components,
        "a22_is_full_E_or_H2_claim": False,
        "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
