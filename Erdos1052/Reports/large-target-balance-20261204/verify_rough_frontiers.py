"""Finite exact identities behind the asymptotic concentration theorem."""
from fractions import Fraction
from itertools import combinations
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "support-cuts-20261204"))
from verify_order_mass import KNOWN, factor


def rough(x, S):
    x = abs(x)
    for p in S:
        while x % p == 0:
            x //= p
    return x


def times(a, b):
    out = {}
    for i, c in a.items():
        for j, d in b.items():
            assert not (i & j)
            out[i | j] = out.get(i | j, 0) + c*d
    return {i: c for i,c in out.items() if c}


def source(n, base, S):
    exps = factor(n)
    cs, ms = {}, {}

    def visit(node, output):
        pending = []
        m = 1
        for q, v in factor(output).items():
            if q != 2 and exps[q] == 1:
                assert v == 1
                pending.append(q)
                visit(q, q+1)
            else:
                m *= q**v
        assert node not in ms
        cs[node], ms[node] = pending, m

    visit(0, base**exps[base]+1)
    assert prod(ms.values()) == (base**exps[base]+1)*prod(Fraction(q+1,q) for q in ms if q)
    subsets = 0
    separates = 0
    for k in range(min(4,len(ms))+1):
        for marks in combinations(ms,k):
            atoms = [ms[q]//rough(ms[q],S) for q in marks]
            ids = {q:1<<i for i,q in enumerate(marks)}
            residual = prod(rough(m,S) if q in ids else m for q,m in ms.items())
            def poly(q):
                f = {ids.get(q,0):rough(ms[q],S) if q in ids else ms[q]}
                for child in cs[q]:
                    f = times(f,poly(child))
                if q:
                    f[0] = f.get(0,0)-1
                    if not f[0]:
                        del f[0]
                return f
            P = poly(0)
            terms = [c*prod(v for j,v in enumerate(atoms) if i & (1<<j)) for i,c in P.items()]
            assert sum(terms) == base**exps[base]+1
            assert len(terms) <= 2**k
            assert sum(abs(c) for c in P.values()) <= 16**k * residual
            assert prod(rough(v,S) for v in terms) == prod(rough(c,S) for c in P.values())
            prime = 2 if base != 2 else 5
            if ms[0] % prime == 0:
                assert all(t % prime == 0 for t in terms)
                assert sum(t % prime != 0 for t in terms+[-1,-base**exps[base]]) == 2
                separates += 1
            subsets += 1
    return subsets, separates


if __name__ == "__main__":
    for n, T in zip(KNOWN,(1,2,2,6,18)):
        f = factor(n)
        assert prod(p**t+1 for p,t in f.items()) == 2*n and max(f.values()) == T
        cases = [(p,source(n,p,{2, p} if p!=2 else {2,5})) for p,t in f.items() if p==2 or t>1]
        print(n, "max exponent", T, "source/subset counts, separated cases", cases)
    for e in range(1,129):
        values = [-1,-5**e,5**e+1]
        assert sum(values)==0 and sum(x%2 for x in values)==2
        assert prod(rough(x,{2,5}) for x in values) == (5**e+1)//2
    print("128 sharpness controls; no evaluation of the asymptotic threshold")

