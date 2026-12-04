"""Exact cofactor intervals and integral run equations on the five controls."""
from fractions import Fraction
from itertools import combinations
from math import prod
from collections import Counter
from sympy import Matrix, factorint, isprime

KNOWN = (6, 60, 90, 87360, 146361946186458562560000)


def powers(n):
    return {int(p): int(t) for p, t in factorint(n).items()}


def anchor_identity(blocks):
    a = blocks[2]
    odd = set(blocks) - {2}
    roots = sorted(p for p in odd if blocks[p] > 1 or
                   (p+1)//2 == 2 or not isprime((p+1)//2))
    seen, H, L, U, V, Z = set(), 0, 0, 1, 1, 1
    for b in roots:
        t = blocks[b]
        h = powers(b**t+1)[2]
        H += h
        U *= (b**t+1) >> h
        V *= b**(t-1)
        z = b
        assert z not in seen
        seen.add(z)
        while 2*z-1 in odd and blocks[2*z-1] == 1:
            z = 2*z-1
            assert z not in seen
            seen.add(z)
            L += 1
        Z *= z
    assert seen == odd and a == H+L-1 and V*Z == (2**a+1)*U
    return len(roots)


def test_hubs(blocks, hubs):
    size = len(hubs)
    index = {p:i for i,p in enumerate(hubs)}
    M = Matrix.zeros(size)
    parts = []
    phi = []
    seen = set()
    for i,p in enumerate(hubs):
        cost = Fraction(1)
        stack = [p]
        while stack:
            q = stack.pop()
            assert q not in seen
            seen.add(q)
            u = q**blocks[q]
            cost *= Fraction(u+1,u)
            for r,v in powers(u+1).items():
                if r in index:
                    M[i,index[r]] += v
                else:
                    assert v == 1 and blocks[r] == 1
                    stack.append(r)
        parts.append(cost)
        phi.append(blocks[p] + (p == 2))
    assert seen == set(blocks) and prod(parts) == 2
    assert all(sum(M[:,i]) == phi[i] for i in range(size))
    lap = Matrix.diag(*phi) - M
    checks = 0
    odd = tuple(range(1,size))
    sub = {odd} | {s for k in (1,2,3) for s in combinations(odd,k)}
    for S in sub:
        if not S:
            continue
        outside = [j for j in range(size) if j not in S]
        b = lap.extract(S,S)
        T = int(b.det())
        A = b.adjugate()
        C = A*M.extract(S,outside)
        assert 0 < T <= prod(int(b[i,i]) for i in range(len(S)))
        for i,j in enumerate(S):
            assert all(0 <= n <= A[i,i] for n in A[i,:])
            upper = prod(hubs[k]**int(C[i,jj]) for jj,k in enumerate(outside))
            lower = hubs[j]**T
            assert lower < upper < 2**int(A[i,i])*lower
            assert Fraction(upper,lower) == prod(parts[k]**int(A[i,l]) for l,k in enumerate(S))
            checks += 1
    return checks


if __name__ == '__main__':
    for n in KNOWN:
        b = powers(n)
        mandatory = {2} | {p for p,t in b.items() if t > 1}
        optional = sorted(set(b)-mandatory)
        sets = {tuple(sorted(b))} | {tuple(sorted(mandatory|set(c)))
                 for k in range(min(3,len(optional))+1) for c in combinations(optional,k)}
        if sets == {(2,)}:
            raise AssertionError
        total = sum(test_hubs(b,H) for H in sets)
        print(n, 'anchors', anchor_identity(b), 'hub choices', len(sets), 'strict intervals',total)
    import sys
    from pathlib import Path
    sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'supply-and-anchors-20261204'))
    from verify_supply import closure
    h,w,n,excess,*_ = closure(1122,43)
    assert (h,w,n,excess) == (320,57,175,238)
    print('1122,43: compressed exactness excluded, dyadic shortfall',1123-h,'ordinary excess',excess)
