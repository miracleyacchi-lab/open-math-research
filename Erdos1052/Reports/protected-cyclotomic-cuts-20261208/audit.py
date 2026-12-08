#!/usr/bin/env python3
"""Exact algebraic regressions; no finite test proves the analytic cut theorem.

This implementation uses SymPy polynomial division/factorization. The independent
checker uses standard-library integer polynomial arithmetic, without importing it.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd, prod
import json
import sympy as sp

X = sp.Symbol('X')
counts = Counter()


def poly(expr):
    return sp.Poly(expr, X, domain=sp.ZZ)


def exact_div(a, b):
    q, r = sp.div(a, b)
    assert r.is_zero
    return q


def plus(n):
    return poly(X**n + 1)


def mixed(u, v):
    assert u > 1 and v > 1 and u % 2 and v % 2 and gcd(u, v) == 1
    return exact_div(plus(u*v)*plus(1), plus(u)*plus(v))


def evaluate_coefficients(c, x):
    z = 0
    for a in reversed(c):
        z = z*x + a
    return z


pairs = [(u, v) for u in range(3, 26, 2) for v in range(u+2, 32, 2)
         if gcd(u, v) == 1]
pairs += [(15, 49), (21, 25), (25, 27), (33, 35)]
pairs = sorted(set(pairs))
for u, v in pairs:
    Q = mixed(u, v)
    d = (u-1)*(v-1)
    assert Q.degree() == d and Q.LC() == 1 and Q.TC() == 1
    A = poly(Q.as_expr().subs(X, -X))
    assert A.eval(1) == 1
    a = [int(A.nth(n)) for n in range(d+1)]
    # Independent denumerant construction, compared with exact polynomial division.
    reps = [0]*(d+1)
    for i in range(d//u+1):
        for j in range((d-i*u)//v+1):
            reps[i*u+j*v] += 1
    assert max(reps) == 1
    for n in range(d+1):
        assert a[n] == reps[n] - (reps[n-1] if n else 0)
        counts['semigroup_coefficient_checks'] += 1
    support = [z for z in a if z]
    assert support == [1 if i % 2 == 0 else -1 for i in range(len(support))]
    c = [int(Q.nth(n)) for n in range(d+1)]
    P = poly(0)
    for j in range(d, 0, -1):
        P += poly(c[j]*X**j)
        if not c[j]:
            continue
        assert P.eval(-1) in (0, 1)
        counts['nonzero_truncations'] += 1
        if int(P.eval(1)) % 2 == 0:
            assert P.eval(-1) == 0
            exact_div(P, plus(1))
            counts['protected_linear_divisions'] += 1
        else:
            assert int(P.eval(1)) % 2 == 1
        # Actual odd integer values; neither these nor polynomials assert a forest.
        for g in (1, 2, 3):
            x = 5**g
            value = int(P.eval(x))
            if int(P.eval(1)) % 2:
                assert value % 2 == 1
            else:
                assert value % (x+1) == 0
                assert (x+1)//2 > 1 and gcd((x+1)//2, 10) == 1
            counts['five_value_checks'] += 1
    Qu = exact_div(plus(u), plus(1))
    Qv = exact_div(plus(v), plus(1))
    assert plus(1)*Qu*Qv*Q == plus(u*v)
    counts['four_factor_identities'] += 1
    counts['coprime_pairs'] += 1
    counts['pairs_with_composite_parameter'] += int(not sp.isprime(u) or not sp.isprime(v))


def cumulative(chain):
    vals = [1]
    for k in chain:
        vals.append(vals[-1]*k)
    return vals


def grid_polynomials(left, right):
    U, V = cumulative(left), cumulative(right)
    assert gcd(U[-1], V[-1]) == 1
    cells = [plus(1)]
    for i, u in enumerate(left, 1):
        cells.append(exact_div(plus(U[i]), plus(U[i-1])))
    for j, v in enumerate(right, 1):
        cells.append(exact_div(plus(V[j]), plus(V[j-1])))
    for i, u in enumerate(left, 1):
        for j, v in enumerate(right, 1):
            m = U[i-1]*V[j-1]
            Q = mixed(u, v)
            C = poly(Q.as_expr().subs(X, X**m))
            assert C.degree() == (U[i]-U[i-1])*(V[j]-V[j-1])
            cells.append(C)
            counts['grid_interior_cells'] += 1
    result = poly(1)
    for C in cells:
        result *= C
    K = U[-1]*V[-1]
    assert result == plus(K)
    counts['expanded_grid_identities'] += 1
    return U, V, cells


grid_cases = [([3], [5]), ([3, 3], [5]), ([3, 3], [5, 5]),
              ([3, 5], [7]), ([3, 7], [5, 5]), ([11], [13, 17]),
              ([15], [7]), ([3], [5, 7]), ([3, 5], [7, 7])]
for left, right in grid_cases:
    U, V, cells = grid_polynomials(left, right)
    du = [1] + [b-a for a, b in zip(U, U[1:])]
    dv = [1] + [b-a for a, b in zip(V, V[1:])]
    K = U[-1]*V[-1]
    weights = [Fraction(a*b, K) for a in du for b in dv]
    assert sum(weights) == 1
    assert sorted(int(C.degree()) for C in cells) == sorted(a*b for a in du for b in dv)
    # The grid refines the chain that first traverses the left and then right axis.
    chain = [Fraction(a, K) for a in du] + [Fraction(b, V[-1]) for b in dv[1:]]
    for t in [Fraction(i, 47) for i in range(1, 60)]:
        G = sum(min(t, z) for z in weights)
        C = sum(min(t, z) for z in chain)
        assert G >= C and 0 < G <= 1
        counts['grid_refinement_checks'] += 1


for p, q in combinations([3, 5, 7, 11, 13], 2):
    assert mixed(p, q) == poly(sp.cyclotomic_poly(2*p*q, X))
    counts['prime_pair_cyclotomic_identities'] += 1
    for i, j in [(1, 1), (2, 1), (1, 2)]:
        d = p**i*q**j
        if int(sp.totient(d)) > 1600:
            continue
        R = p*q
        assert poly(sp.cyclotomic_poly(2*d, X)) == poly(mixed(p, q).as_expr().subs(X, X**(d//R)))
        counts['prime_power_compositions'] += 1


for K in [1, 9, 25, 45, 75, 105, 187, 225, 525, 2431]:
    degrees = [int(sp.totient(d)) for d in sp.divisors(K)]
    assert sum(degrees) == K
    counts['totient_degree_sums'] += 1

K = 187
t = Fraction(16, K)
new = sum(min(t, Fraction(z, K)) for z in [1, 10, 16, 160])
old = max(sum(min(t, Fraction(z, K)) for z in w)
          for w in [[1, 10, 176], [1, 16, 170]])
assert (new, old) == (Fraction(43, K), Fraction(33, K))

# Boundary: the same parity/gcd filter does not certify every primitive factor.
Q = poly(sp.cyclotomic_poly(210, X))
P = poly(X**48-X**47+X**46+X**43)
companion = exact_div(plus(105), Q)
assert P == poly(sum(Q.nth(j)*X**j for j in range(43, 49)))
assert Q.nth(42) == -1 and P.eval(1) == 2 and P.eval(-1) == 2
assert sp.gcd(P, companion).degree() == 0
for g in (1, 2, 3):
    assert P.eval(5**g) > Q.eval(5**g) and P.eval(5**g) % 2 == 0
    counts['uncovered_ternary_controls'] += 1


# Exact complete-source controls, with both source closures and supply uniqueness.
def closure(source):
    queue = []
    roots = []
    seen = set()
    c = 0
    factors = {int(p):int(k) for p, k in sp.factorint(source).items()}
    for p, k in factors.items():
        if p in (2, 5):
            continue
        assert k == 1
        queue.append(p)
        roots.append(p)
    rows = {}
    while queue:
        p = queue.pop()
        assert p not in seen
        seen.add(p)
        f = {int(q):int(k) for q, k in sp.factorint(p+1).items()}
        children = []
        for q, k in f.items():
            if q in (2, 5):
                continue
            assert k == 1 and q < p
            queue.append(q)
            children.append(q)
        rows[p] = (2**f.get(2, 0)*5**f.get(5, 0), children)
    return roots, rows

for a, e in [(2, 1), (6, 1), (18, 4)]:
    r2, d2 = closure(2**a+1)
    r5, d5 = closure(5**e+1)
    assert set(d2).isdisjoint(d5)
    Pset = set(d2)|set(d5)
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in Pset) == 2**(a+1)*5**e*prod(Pset)
    counts['known_exact_E'] += 1
    for Q0, rows in [(2**a+1, d2), (5**e+1, d5)]:
        labels = sorted(rows)
        for mask in range(1 << len(labels)):
            Aset = {p for i, p in enumerate(labels) if (mask >> i) & 1}
            if any(q not in Aset for p in Aset for q in rows[p][1]):
                continue
            consumed = {q for p in Aset for q in rows[p][1]}
            T = prod(p for p in Aset if p not in consumed)
            S = prod(rows[p][0] for p in Aset)
            F = prod((Fraction(p+1, p) for p in Aset), start=Fraction(1))
            assert S == T*F
            Uset = set(labels)-Aset
            SU = prod(rows[p][0] for p in Uset)
            FU = prod((Fraction(p+1, p) for p in Uset), start=Fraction(1))
            direct = Q0//prod(p for p in labels if p not in {q for z in labels for q in rows[z][1]})
            L = direct*SU*T
            assert L == Q0*FU
            if Uset:
                assert Fraction(L-Q0, L) <= sum((Fraction(1,p+1) for p in Uset), start=Fraction(0))
                if Q0 == 5**e+1:
                    assert L % 2 == 0
                    counts['actual_five_cut_parity'] += 1
            counts['actual_downward_cut_identities'] += 1

print(json.dumps({'status':'PASS','sympy':sp.__version__,'counts':dict(sorted(counts.items())),
                  'example_187':{'new':str(new),'previous_best_two_step':str(old)},
                  'h2_witnesses':0,
                  'scope':'Exact finite algebraic controls; asymptotic universal statements rest on paper proofs and the cited Subspace Theorem.'},
                 indent=2, sort_keys=True))
