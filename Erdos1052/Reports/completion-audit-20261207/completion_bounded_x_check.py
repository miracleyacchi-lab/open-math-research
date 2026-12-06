#!/usr/bin/env python3
"""Small actual arithmetic controls for the bounded-X completion audit.

No hypothetical infinite forest, nonprime surrogate, or H2 witness is
represented as an actual solution. Standard library only.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import gcd, prod
from pathlib import Path
import json


@lru_cache(None)
def factor(n):
    out = []
    d = 2
    while d * d <= n:
        e = 0
        while n % d == 0:
            n //= d
            e += 1
        if e:
            out.append((d, e))
        d = 3 if d == 2 else d + 2
    if n > 1:
        out.append((n, 1))
    return tuple(out)


def forest(T):
    supply = Counter(dict(factor(T)))
    roots = sorted(p for p in supply if p not in (2, 5))
    pending, nodes, rows = roots[:], set(), {}
    while pending:
        p = pending.pop()
        if p in nodes:
            continue
        nodes.add(p)
        row = dict(factor(p + 1))
        rows[p] = row
        supply.update(row)
        pending += [q for q in row if q not in (2, 5)]
    legal = all(supply[p] == 1 for p in nodes)
    H = sum(row.get(2, 0) for row in rows.values())
    W = dict(factor(T)).get(5, 0) + sum(row.get(5, 0) for row in rows.values())
    F = prod((Fraction(p + 1, p) for p in nodes), start=Fraction(1))
    if legal:
        assert T * F == 2 ** (H + dict(factor(T)).get(2, 0)) * 5 ** W
    return {"T": T, "roots": roots, "nodes": sorted(nodes), "legal": legal,
            "H": H, "W": W, "F": [F.numerator, F.denominator]}


def main():
    controls = []
    for a, e in [(2, 1), (6, 1), (18, 4)]:
        D2, D5 = forest(2 ** a + 1), forest(5 ** e + 1)
        assert D2["legal"] and D5["legal"]
        assert not set(D2["nodes"]) & set(D5["nodes"])
        P = sorted(D2["nodes"] + D5["nodes"])
        lhs = (2 ** a + 1) * (5 ** e + 1) * prod(p + 1 for p in P)
        rhs = 2 ** (a + 1) * 5 ** e * prod(P)
        assert lhs == rhs
        X, Y = D2["W"], D5["H"]
        assert Y == (5 ** X).bit_length() - 1
        assert a - D2["H"] == Y
        controls.append({"a": a, "e": e, "X": X, "Y": Y, "ordinary_primes": P,
                         "n": 2 ** a * 5 ** e * prod(P), "H2": False,
                         "reason_not_H2": "e < 41"})

    relative = []
    for g, a in [(2, 6), (2, 18), (6, 18)]:
        base, full = forest(2 ** g + 1), forest(2 ** a + 1)
        Q, rem = divmod(2 ** a + 1, 2 ** g + 1)
        assert rem == 0 and (a // g) % 2 == 1
        tail = forest(Q)
        assert all(x["legal"] for x in [base, full, tail])
        assert not set(base["nodes"]) & set(tail["nodes"])
        assert set(base["nodes"]) | set(tail["nodes"]) == set(full["nodes"])
        assert tail["W"] == full["W"] - base["W"]
        relative.append({"g": g, "a": a, "t": a // g, "relative_charge": tail["W"]})

    # Actual individually admissible sources, not claimed to share a full E.
    A, B = forest(2 ** 6 + 1), forest(2 ** 22 + 1)
    assert A["legal"] and B["legal"]
    assert A["W"] == 1 and B["W"] == 4
    assert 7 in A["nodes"] and 7 in B["nodes"]
    assert gcd(2 ** 6 + 1, 2 ** 22 + 1) == 5
    host_exponent = 66
    assert factor(13) == ((13, 1),) and factor(2113) == ((2113, 1),)
    assert pow(2, host_exponent, 13) == 12
    assert pow(2, host_exponent, 2113) == 2112
    assert (13 + 1) % 7 == 0 and (2113 + 1) % 7 == 0

    result = {"status": "PASS", "known_exact_E_controls": controls,
              "relative_source_controls": relative,
              "nonclosure_under_join": {
                  "individual_source_exponents": [6, 22],
                  "individual_sources_ordinary_admissible": True,
                  "charges": [A["W"], B["W"]],
                  "shared_leaf": 7, "join_exponent": host_exponent,
                  "distinct_root_suppliers_of_7": [13, 2113],
                  "join_source_ordinary_admissible": False,
                  "full_E_claim_for_a22": False},
              "scope": "Finite actual integer controls only. No bounded-X finiteness proof and no H2 solution."}
    target = Path(__file__).with_suffix(".json")
    target.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": "PASS", "exact_E_controls": 3,
                      "relative_source_controls": 3, "actual_join_obstruction": True,
                      "output": str(target)}, indent=2))


if __name__ == "__main__":
    main()
