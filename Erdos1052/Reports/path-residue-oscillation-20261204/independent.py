"""Independent SymPy selected-factor audit; local source closures, not H2 solutions."""
import json
from functools import lru_cache
from math import prod
from random import Random
import sympy as sp

Z = sp.Symbol('Z')
rng = Random(105220261204)
counts = dict(local_trees=0, selected_factors=0, arbitrary_assignments=0,
              subtree_assignments=0, path_assignments=0, nonzero=0,
              zero=0, exact_valuation_bounds=0, exact_norm_bounds=0,
              zero_fallback=0, uniform_bounds=0)


def local_tree(p):
    rows, seen = [], set()
    def visit(v, parent):
        if v in (2, 5) or v in seen:
            raise ValueError('ordinary multiplicity')
        seen.add(v)
        factors = sp.factorint(v + 1)
        h, w = int(factors.pop(2, 0)), int(factors.pop(5, 0))
        if any(m != 1 for m in factors.values()):
            raise ValueError('ordinary square')
        i = len(rows)
        rows.append((v, parent, h, w))
        for child in sorted(factors):
            visit(int(child), i)
    visit(p, -1)
    if prod(v+1 for v, _, _, _ in rows) >= 2*prod(v for v, _, _, _ in rows):
        raise ValueError('abundance')
    return rows


@lru_cache(None)
def factors(n, q):
    return [sp.Poly(f, Z, domain=sp.ZZ) for f, _ in sp.factor_list(Z**q + 2**n, Z)[1]]


def check(rows, n, q, j, ch, I):
    p = rows[0][0]
    H = sum(r[2] for r in rows)
    W = sum(r[3] for r in rows)
    J = sum(j)
    P, js, ideals = {}, {}, {}
    for i in reversed(range(len(rows))):
        _, _, h, w = rows[i]
        js[i] = j[i] + sum(js[c] for c in ch[i])
        P[i] = 2**h*5**w*prod(P[c] for c in ch[i]) - Z**js[i]
        val = [q*h-n*j[i]]
        for c in ch[i]:
            val = [a+b for a in val for b in ideals[c]]
        ideals[i] = [0]+val
    P = sp.Poly(P[0], Z, domain=sp.ZZ)
    assert P.eval(1) == p
    m, M = min(ideals[0]), max(ideals[0])
    Delta = M-m
    assert len(ideals[0]) == I
    U = next(U for U in factors(n,q) if U.eval(1)%p == 0)
    D = U.degree()
    assert n*D % q == 0
    N = n*D//q
    assert abs(U.eval(0)) == 2**N and 0 < U.eval(1) < 9*2**N
    counts['selected_factors'] += 1
    R = abs(int(sp.resultant(U,P)))
    assert R%p == 0
    if R:
        counts['nonzero'] += 1
        v = (R & -R).bit_length()-1
        assert v*q >= D*(n*J+m)
        counts['exact_valuation_bounds'] += 1
        assert R**q <= 2**(D*(n*J+M))*5**(q*D*W)*I**(q*D)
        assert p**q <= 2**(D*Delta)*5**(q*D*W)*I**(q*D)
        counts['exact_norm_bounds'] += 1
    else:
        counts['zero'] += 1
        assert U.eval(1)==p and J>D and H<=N+4
        assert n<=Delta+4*q
        counts['zero_fallback'] += 1
    assert p <= 2**(Delta+4*q)*5**(q*W)*I**q
    counts['uniform_bounds'] += 1


for n in range(1, 23):
    for p in sorted(sp.factorint(2**n+1)):
        if p in (2,5):
            continue
        try:
            rows = local_tree(int(p))
        except ValueError:
            continue
        ch = [[] for _ in rows]
        for i,(_,parent,_,_) in enumerate(rows):
            if parent >= 0:
                ch[parent].append(i)
        H, I = {}, {}
        for i in reversed(range(len(rows))):
            H[i] = rows[i][2] + sum(H[c] for c in ch[i])
            I[i] = 1+prod(I[c] for c in ch[i])
        selected = {v[0] for v in ch if v}
        paths = []
        for i in range(len(rows)):
            if i not in selected:
                path = [i]
                while ch[path[-1]]:
                    path.append(ch[path[-1]][0])
                paths.append(path)
        counts['local_trees'] += 1
        for q in range(1,9):
            assignments = [('arbitrary_assignments', [rng.randrange(4) for _ in rows])]
            J = [q*H[i]//n for i in range(len(rows))]
            assignments.append(('subtree_assignments', [J[i]-sum(J[c] for c in ch[i]) for i in range(len(rows))]))
            j=[0]*len(rows)
            for path in paths:
                s=[0]
                for i in path:
                    s.append(s[-1]+rows[i][2])
                r=sorted(set(q*x%n for x in s))
                gaps=[((r[(i+1)%len(r)]-r[i])%n or n, r[(i+1)%len(r)]) for i in range(len(r))]
                _,cut=max(gaps)
                lift=lambda x: x+n if x<cut else x
                L=[(q*x-lift(q*x%n)+lift(0))//n for x in s]
                for i,v in enumerate(path):
                    j[v]=L[i+1]-L[i]
            assignments.append(('path_assignments', j))
            for key,j in assignments:
                assert all(v>=0 for v in j)
                check(rows,n,q,j,ch,I[0]); counts[key]+=1
print(json.dumps({'status':'PASS','counts':counts,'scope':'Independent exact SymPy factorization/resultant controls on actual local binary prime trees, not full H2 solutions.'},indent=2))
