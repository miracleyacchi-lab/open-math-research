"""Exact finite controls for source rank and forest coefficient identities.

These are regressions for paper proofs, not an H2 solver or a formal proof.
Factorization proposals are checked by multiplication and trial primality.
"""
import json
import math
from functools import lru_cache
import sympy as sp


@lru_cache(None)
def prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, math.isqrt(n) + 1, 2))


@lru_cache(None)
def factors(n):
    fs = {int(p): int(k) for p, k in sp.factorint(n).items()}
    assert math.prod(p**k for p, k in fs.items()) == n
    assert all(prime(p) and k > 0 for p, k in fs.items())
    return fs


def val(n, p):
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def has_order(base, p, order):
    return (pow(base, order, p) == 1 and
            all(pow(base, order // q, p) != 1 for q in factors(order)))


source_records = []
for base, exponents in [(2, range(4, 31)), (5, range(2, 15))]:
    records = []
    for n in exponents:
        value = base**n + 1
        fs = factors(value)
        choices = [p for p in fs if p not in (2, 5) and has_order(base, p, 2*n)]
        assert choices
        records.append({'exponent': n, 'value': value, 'primitive_prime': min(choices)})
    M = sp.Matrix([[val(x['value'], y['primitive_prime']) for y in records] for x in records])
    assert all(M[i, j] == 0 for i in range(M.rows) for j in range(i+1, M.cols))
    assert all(M[i, i] > 0 for i in range(M.rows))
    assert M.det() == math.prod(M[i, i] for i in range(M.rows))
    source_records.append({'base': base, 'rank': M.rank(), 'records': records})
assert (2**2+1) // 5 == 1 and 2**3+1 == (2**1+1)**2


def closure(a, e):
    pending = [p for p in factors(2**a+1) if p not in (2, 5)]
    pending += [p for p in factors(5**e+1) if p not in (2, 5)]
    seen = set()
    while pending:
        p = pending.pop()
        if p in seen:
            continue
        seen.add(p)
        pending += [q for q in factors(p+1) if q not in (2, 5)]
    return sorted(seen)


row_records = []
for a, e in [(2, 1), (4, 1), (6, 1), (8, 2), (10, 3), (18, 4)]:
    P = closure(a, e)
    M = sp.Matrix([[val(q+1, p) - int(p == q) for q in P] for p in P])
    assert M.det() == (-1)**len(P)
    assert all(x.q == 1 for x in M.inv())
    row_records.append({'a': a, 'e': e, 'ordinary_primes': P, 'rank': M.rank(),
                        'determinant': int(M.det())})


Z, U = sp.symbols('Z U')
polynomial_records = []
for H in range(4, 65):
    P = U*Z**H-U*Z-Z-Z**2-sum(Z**k for k in range(4, H))+1
    assert P.subs({Z: 2, U: 5}) == 2**(H+2)+1
    rhs = [2**(H+2), 10, 2, 4] + [2**k for k in range(4, H)]
    assert len(set(rhs+[5*2**H])) == H+1 and sum(rhs) == 5*2**H
    r = sp.Poly(P.subs(U, 5)-Z**(H+2)-1, Z)
    carry = 0
    carries = []
    for j in range(H+3):
        numerator = carry+int(r.nth(j))
        assert numerator % 2 == 0
        carry = numerator//2
        carries.append(carry)
    assert carries == [0, -3, -2] + [-1]*(H-3) + [2, 1, 0]
    if H % 2 == 0:
        A = Z**H-Z
        B = P.subs(U, 0)
        assert sp.gcd(A, B) == 1
    polynomial_records.append({'H': H, 'minimal_relation_terms': len(rhs)+1,
                               'carry_alphabet': sorted(set(carries))})


# Genuine complete fifth unitary-perfect example, outside H2 since e=4.
a, e = 18, 4
P = closure(a, e)
n = 2**a*5**e*math.prod(P)
assert (2**a+1)*(5**e+1)*math.prod(p+1 for p in P) == 2*n
assert n == 146361946186458562560000
binary_roots = [p for p in factors(2**a+1) if p not in (2, 5)]
D2 = set()


@lru_cache(None)
def tree(p):
    D2.add(p)
    fs = factors(p+1)
    children = [q for q in fs if q not in (2, 5)]
    assert all(fs[q] == 1 for q in children)
    return sp.expand(Z**fs[2]*U**fs.get(5, 0)*math.prod(tree(q) for q in children)-1)


PF = sp.expand(math.prod(tree(p) for p in binary_roots))
assert PF.subs({Z: 2, U: 5}) == (2**a+1)//5
L = sp.Poly(PF, U).LC()
expected = Z**4*(Z**4-Z-1)*(Z**4-Z**2-1)
assert sp.expand(L-expected) == 0
for Q in [Z**4-Z-1, Z**4-Z**2-1]:
    assert Q.subs(Z, 1) < 0 and Q.subs(Z, sp.Rational(3, 2)) > 0

print(json.dumps({
    'status': 'PASS',
    'scope': 'FINITE_PAPER_PROOF_REGRESSIONS_NOT_H2',
    'source_independence': source_records,
    'row_lattice_controls': row_records,
    'free_polynomial_controls': len(polynomial_records),
    'free_polynomial_H_range': [4, 64],
    'even_H_coprime_coefficient_controls': sum(H % 2 == 0 for H in range(4,65)),
    'wall_control': {'a': a, 'e': e, 'n': n, 'binary_roots': binary_roots,
                     'binary_vertices': sorted(D2), 'leading_U_coefficient': str(sp.factor(L)),
                     'positive_roots_in_1_to_3_over_2': 2, 'is_H2_witness': False},
    'new_H2_witnesses': 0,
    'fresh_lean_runs': 0,
}, indent=2))
