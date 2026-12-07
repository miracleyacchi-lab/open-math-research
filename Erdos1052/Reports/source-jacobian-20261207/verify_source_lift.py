"""Exact controls for a universal paper proof, not an H2 exponent search.

The separate probe supplies genuine finite prime trees. Polynomial coefficient
derivatives are compared with the row recursion and ancestor-path formula.
The known fifth unitary-perfect number checks both complete source lifts.
"""
from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
with redirect_stdout(StringIO()):
    probe = runpy.run_path(str(HERE / 'signature_probe.py'))
records = probe['records']


def at(poly, x, order=0):
    total = Fraction(0)
    for i in range(order, len(poly)):
        factor = 1
        for j in range(order):
            factor *= i-j
        total += poly[i] * factor * x ** (i-order)
    return total


def log_derivative(p, x):
    pol = records[p]['polynomial']
    return x * at(pol, x, 1) / at(pol, x)


row_l = {}
largest = (Fraction(-1), None)
path_count = 0
for p, record in records.items():
    pol = record['polynomial']
    labels = record['labels']
    degree = len(pol)-1
    assert degree == sum(records[q]['h'] for q in labels)
    assert pol[-1] == 5 ** sum(records[q]['w'] for q in labels)
    row_l[p] = Fraction(p+1, p) * (record['h'] +
                  sum((row_l[q] for q in record['children']), Fraction(0)))
    ell = log_derivative(p, 2)
    assert ell == row_l[p]
    eps = ell-degree
    parent = {}
    for q in labels:
        for c in records[q]['children']:
            assert c not in parent
            parent[c] = q
    ancestor_sum = Fraction(0)
    for q in labels:
        b = Fraction(q+1, q)
        u = q
        while u in parent:
            u = parent[u]
            b *= Fraction(u+1, u)
        assert b < Fraction(q+1, q-1)
        ancestor_sum += records[q]['h'] * (b-1)
        path_count += 1
    assert ancestor_sum == eps
    vertex_cost = sum((Fraction(records[q]['h'], q-1)
                       for q in labels), Fraction(0))
    leaves = [q for q in labels if not records[q]['children']]
    leaf_cost = sum((Fraction(records[q]['h']+1, q-1)
                    for q in leaves), Fraction(0))
    assert 0 < eps < 2*vertex_cost < 2*leaf_cost < Fraction(197,24)
    curvature = ell + 4*at(pol, 2, 2)/p-ell*ell
    assert curvature < 0
    if eps > largest[0]:
        largest = (eps, p)

selected_roots = sorted({p for ps in probe['examples'].values()
                         for p in ps[:3]} | {13,37,109,313,19051,163483})
decay_checks = 0
for p in selected_roots:
    degree = len(records[p]['polynomial'])-1
    eps2 = log_derivative(p, 2)-degree
    previous = eps2
    for x in (Fraction(5,2), Fraction(3), Fraction(4), Fraction(10)):
        eps = log_derivative(p, x)-degree
        assert 0 < eps < previous
        assert eps <= Fraction(2,x)*eps2
        previous = eps
        decay_checks += 1

# Complete known E control: Wall's fifth unitary-perfect number, e=4<41.
# It is not a new H2 witness and is not used to test the H2-only slope margin.
a,e,c = 18,4,1
binary_roots = (13,37,109)
five_roots = (313,)
binary_labels = set().union(*(records[p]['labels'] for p in binary_roots))
five_labels = set().union(*(records[p]['labels'] for p in five_roots))
assert not binary_labels.intersection(five_labels)
all_labels = binary_labels | five_labels
assert sum(records[p]['h'] for p in all_labels) == a
assert c + sum(records[p]['w'] for p in all_labels) == e


def product(values):
    ans = Fraction(1)
    for value in values:
        ans *= value
    return ans


def source_profile(roots, multiplier, x):
    value = multiplier*product(at(records[p]['polynomial'],x) for p in roots)
    degree = sum(len(records[p]['polynomial'])-1 for p in roots)
    ell = sum((log_derivative(p,x) for p in roots), Fraction(0))
    return value,degree,ell


s2,h2,l2 = source_profile(binary_roots,5**c,2)
s5,h5,l5 = source_profile(five_roots,2,2)
assert s2 == 2**a+1 and s5 == 5**e+1
assert h2+h5 == a
E2prime = s2*l2/2-a*2**(a-1)
E5prime = s5*l5/2
Rprime = s2*s5*(l2+l5-Fraction(a*2**a,2**a+1))/2
assert E2prime < 0 < E5prime
assert Rprime > 0
assert all(x.denominator == 1 for x in (E2prime,E5prime,Rprime))
whole_abundance = product(Fraction(p+1,p) for p in all_labels)
assert whole_abundance == Fraction(2,1)/((1+Fraction(1,2**a))*(1+Fraction(1,5**e)))
for x in (Fraction(2),Fraction(3),Fraction(4)):
    S2,_,_ = source_profile(binary_roots,5**c,x)
    S5,_,_ = source_profile(five_roots,2,x)
    left = S2*S5*product(at(records[p]['polynomial'],x)+1 for p in all_labels)
    right = 2*5**e*x**a*product(at(records[p]['polynomial'],x) for p in all_labels)
    assert left == right
    if x>2:
        assert S2 < x**a+1
        assert S5 > 5**e+1
        assert S2*S5 > (x**a+1)*(5**e+1)

assert 2*(Fraction(19,6)+Fraction(15,16)) == Fraction(197,24)
assert -9+Fraction(197,24)+Fraction(1,2) == -Fraction(7,24)
assert Fraction(32,25)<Fraction(4,3)
assert Fraction(128,125)<Fraction(16,13)<Fraction(4,3)

result = {
    'status':'PASS',
    'scope':'EXACT_CONTROLS_FOR_UNIVERSAL_PAPER_PROOF_NOT_H2_SEARCH',
    'genuine_tree_coefficient_vs_recursive_derivatives':len(records),
    'ancestor_paths_checked':path_count,
    'genuine_tree_strict_leaf_bounds_and_curvatures':len(records),
    'finite_decay_controls':decay_checks,
    'largest_single_tree_epsilon_in_probe':{
        'root':largest[1], 'exact':str(largest[0])},
    'known_Wall_E_control':{
        'a':a,'e':e,'H2':False,'E2_prime_at_2':str(E2prime),
        'E5_prime_at_2':str(E5prime),'R_prime_at_2':str(Rprime),
        'whole_abundance':str(whole_abundance)},
    'finite_checks_prove_universal_bound':False,
    'new_H2_witnesses':0,
    'fresh_lean_runs':0,
}
HERE.joinpath('verify_source_lift.json').write_text(
    json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
