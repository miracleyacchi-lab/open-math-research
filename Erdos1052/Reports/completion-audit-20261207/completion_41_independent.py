#!/usr/bin/env python3
"""Independent exact replay of the historical 41 exclusion.

Python standard library only.  The finite enumeration is combined with the
analytically summed infinite tail documented in GLOBAL_41_COROLLARY.md.
This does not prove the H2 uniform bound or the Erdős finiteness conjecture.
"""

from fractions import Fraction
from math import prod
import json


def factor(n):
    out = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = 1
    return out


def smooth_tail(bound):
    """4 sum 1/(2^h 5^w), h>=1,w>=0,h+w odd,2^h 5^w>B."""
    total = Fraction(0)
    rows = []
    w = 0
    while 2 * 5**w <= bound:
        h = 1 if w % 2 == 0 else 2
        while 2**h * 5**w <= bound:
            h += 2
        term = Fraction(4, 3 * 2**h * 5**w)
        total += term
        rows.append({"w": w, "first_h": h, "h_series": str(term)})
        w += 1
    cutoff = w
    # Each infinite w-parity tail has ratio 1/25 after the h-series is summed.
    for parity in (0, 1):
        first_w = cutoff if cutoff % 2 == parity else cutoff + 1
        first_h = 1 if parity == 0 else 2
        term = Fraction(4, 3 * 2**first_h * 5**first_w) * Fraction(25, 24)
        total += term
        rows.append({"first_w": first_w, "first_h": first_h,
                     "infinite_w_step": 2, "double_series": str(term)})
    return 4 * total, rows


def run():
    bound = 1000
    closure, children = {}, {}
    for p in range(3, bound + 1, 2):
        if p == 5 or factor(p) != {p: 1}:
            continue
        if p not in (3, 41) and p % 3 != 1:
            continue
        fac = {q: v for q, v in factor(p + 1).items() if q not in (2, 5)}
        if any(v != 1 or q not in closure for q, v in fac.items()):
            continue
        descendants = {p}
        for q in fac:
            if descendants & closure[q]:
                break
            descendants |= closure[q]
        else:
            closure[p] = descendants
            children[p] = set(fac)
    eligible = {p for p, support in closure.items()
                if not (7 in support and p != 7 and 41 not in support)}
    assert all(children[p] <= eligible for p in eligible)

    components, todo = [], set(eligible)
    while todo:
        component = {min(todo)}
        while True:
            expanded = component | {p for p in eligible if children[p] & component}
            expanded |= set().union(*(children[p] for p in component))
            if expanded == component:
                break
            component = expanded
        components.append(component)
        todo -= component

    prefix_bound, root_bound, assignment_count = Fraction(1), 0, 0
    component_records = []
    for component in components:
        vertices, feasible = sorted(component), []
        for mask in range(1 << len(vertices)):
            support = {p for i, p in enumerate(vertices) if mask >> i & 1}
            if not (component & {3, 7, 41}) <= support:
                continue
            if any(not children[p] <= support for p in support):
                continue
            if any(sum(q in children[p] for p in support) > 1 for q in support):
                continue
            abundance = prod((Fraction(p + 1, p) for p in support), start=Fraction(1))
            roots = len(support) - sum(len(children[p]) for p in support)
            feasible.append((abundance, roots, sorted(support)))
        best = max(feasible)
        roots = max(row[1] for row in feasible)
        component_records.append({"vertices": vertices,
                                  "feasible_subsets": len(feasible),
                                  "maximizer": best[2], "product": str(best[0]),
                                  "root_maximum": roots})
        prefix_bound *= best[0]
        root_bound += roots
        assignment_count += len(feasible)

    tail, tail_rows = smooth_tail(bound)
    beta = Fraction(2 * root_bound, bound) + tail
    upper = prefix_bound / (1 - beta)
    required = Fraction(2**7, 2**6 + 1) * Fraction(5**3, 5**3 + 1)
    assert len(eligible) == 27 and len(components) == 7 and assignment_count == 31
    assert prefix_bound == Fraction(171798691840000000, 91174449403139467)
    assert tail == Fraction(2303, 144000) and beta == Fraction(4319, 144000)
    assert upper == Fraction(24739011624960000000000, 12735338267079923890027)
    assert required == Fraction(1600, 819) and upper < required

    # The e=1,2 extensions use ordinary-prime multiplicity, not numerical search.
    assert (5 + 1) % 3 == 0 and (41 + 1) % 3 == 0
    assert (5**2 + 1) % 13 == 0 and (13 + 1) % 7 == 0 and (41 + 1) % 7 == 0
    residues = [r for r in range(20) if pow(2, r, 25) == 24]
    assert residues == [10] and pow(2, 20, 25) == 1
    assert 2**10 + 1 == 25 * 41
    retained_a = 2173610
    assert retained_a % 20 == 10 and (retained_a // 10) % 2 == 1

    controls = []
    for a, e, support in [(2, 1, [3]), (6, 1, [3, 7, 13]),
                          (18, 4, [3, 7, 11, 13, 19, 37, 79, 109, 157, 313])]:
        lhs = (2**a + 1) * (5**e + 1) * prod(p + 1 for p in support)
        rhs = 2**(a + 1) * 5**e * prod(support)
        assert lhs == rhs and 41 not in support
        assert factor(2**a + 1).get(5, 0) <= 1
        controls.append({"a": a, "e": e, "n": 2**a * 5**e * prod(support),
                         "exact_E": True, "inside_H2": False})
    # This actual E example prevents moving the odd-e '3 is in five forest'
    # argument to even e: 109 is a binary root, and 109 -> 11 -> 3.
    assert (2**18 + 1) % 109 == 0 and (109 + 1) % 11 == 0 and (11 + 1) % 3 == 0

    return {"status": "PASS", "scope": "historical 41 theorem and integrated consequences; not H2",
            "cutoff": bound, "eligible_count": len(eligible), "eligible": sorted(eligible),
            "component_count": len(components), "feasible_subset_count": assignment_count,
            "components": component_records, "prefix_bound": str(prefix_bound),
            "small_root_bound": root_bound, "smooth_tail_rows": tail_rows,
            "smooth_tail": str(tail), "total_reciprocal_tail": str(beta),
            "global_upper": str(upper), "required_lower": str(required),
            "strict_margin": str(required - upper),
            "minus_one_mod_25_residues": residues,
            "retained_a": retained_a, "retained_a_has_no_full_E_completion": True,
            "full_binary_source_admissibility_tested": False,
            "known_E_controls": controls, "lean_checked": False}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, ensure_ascii=False))
