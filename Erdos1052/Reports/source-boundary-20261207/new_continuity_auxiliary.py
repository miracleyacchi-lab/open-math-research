#!/usr/bin/env python3
"""Exact finite auxiliary checks for the H2 containment e-monotonicity integration.
This does not enumerate exact E solutions and is not an H2 finiteness proof.
"""
from itertools import product
from pathlib import Path
import json

def h2_used_e_filter(e):
    return (
        (e % 2 == 0 or e % 6 == 1)
        and e % 12 != 6
        and e % 24 != 12
        and e % 8 != 0
    )

def odd_e_direct_charge(e, c):
    return e % 2 == 0 or c == 1

# All predicates in h2_used_e_filter have period 24.
residues = [r for r in range(24) if h2_used_e_filter(r)]
assert residues == [1, 2, 4, 7, 10, 13, 14, 19, 20, 22]
assert all(r % 3 != 0 for r in residues)
assert all(h2_used_e_filter(r + 24) == h2_used_e_filter(r) for r in range(24))

# With c,c' in {0,1}, e'-e=dW+c'-c and dW>=0, decrease can only be
# dW=0,c=1,c'=0. The representative e=48+r ensures e,e'>=41.
decrease_cases = []
surviving_cases = []
tested = 0
for r,c,cp,dw in product(range(24), range(2), range(2), range(4)):
    e = 48 + r
    ep = e + dw + cp - c
    tested += 1
    if ep < e:
        assert (dw,c,cp) == (0,1,0)
        decrease_cases.append((r,c,cp,dw))
    if not (h2_used_e_filter(e) and h2_used_e_filter(ep)):
        continue
    if not (odd_e_direct_charge(e,c) and odd_e_direct_charge(ep,cp)):
        continue
    assert ep >= e
    surviving_cases.append((r,c,cp,dw))

# dW>=1 already gives dW+c'-c>=0; dW>=4 requires no further residue search.
assert all(dw + cp - c >= 0
           for c,cp,dw in product(range(2), range(2), [1,2,3,4]))
assert len(decrease_cases) == 24
assert not [
    r for r in range(24)
    if h2_used_e_filter(48+r)
    and h2_used_e_filter(47+r)
    and odd_e_direct_charge(48+r,1)
    and odd_e_direct_charge(47+r,0)
]

output = {
    "status": "PASS",
    "scope": "Complete modulo-24 auxiliary implication and finite c,c',dW case split; not a search for E or H2 solutions.",
    "used_e_predicate_period": 24,
    "all_residue_classes_checked": 24,
    "admitted_residues_mod_24": residues,
    "admitted_residues_divisible_by_3": [],
    "enumerated_auxiliary_charge_cases": tested,
    "algebraically_possible_decrease_cases": len(decrease_cases),
    "decrease_cases_surviving_both_H2_filters_and_odd_e_charge_rule": 0,
    "surviving_auxiliary_cases": len(surviving_cases),
    "large_dW_argument": "For every dW>=1 and c,c' in {0,1}, dW+c'-c>=0; only dW=0 can decrease.",
    "conditional_arithmetic_conclusion": "If both e,e' satisfy the used H2 filters, c,c'<=1, odd e implies c=1 at each endpoint, and e'-e=dW+c'-c with dW>=0, then e'>=e.",
    "full_forest_or_analytic_theorem_verified": False,
    "lean_run": False
}
path = Path(__file__).with_name("new_continuity_auxiliary.json")
path.write_text(json.dumps(output, indent=2) + "\n")
print(json.dumps(output, indent=2))
