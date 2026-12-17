#!/usr/bin/env python3
"""Finite exact regressions for the local merge obstructions (not a proof over all fields)."""
from itertools import product, combinations
from math import comb
from collections import defaultdict


def rank(rows,p):
    B={}
    for row in rows:
        row=[x%p for x in row]
        for j,b in sorted(B.items()):
            if row[j]: row=[(a-row[j]*c)%p for a,c in zip(row,b)]
        j=next((j for j,a in enumerate(row) if a),None)
        if j is not None: B[j]=[a*pow(row[j],-1,p)%p for a in row]
    return len(B)


def compositions(s,k):
    if k==1:
        yield (s,);return
    for a in range(s+1):
        for b in compositions(s-a,k-1):yield (a,)+b


def count_patterns():
    total=0
    for q in range(5,11):
        for s in range(5,q+1):
            for t in range(1,5):
                # First s coordinates are active for C. Inactive groups cannot be absent.
                for missing in (-1,*range(s)):
                    base=[int(j!=missing) for j in range(q)]
                    ids=[j for j in range(q) if j!=missing]
                    for extra in range(q+t-sum(base)):
                        for a in compositions(extra,len(ids)):
                            m=base[:]
                            for j,v in zip(ids,a):m[j]+=v
                            assert sum(m)<=q+t-1
                            assert any(1<=m[i]+m[j]<=2 for i,j in combinations(range(s),2)),(q,s,t,m)
                            total+=1
    print('singleton/missing-group capacity patterns',total,'PASS')


def local_quartic():
    E=[(0,2,2),(1,1,2),(1,2,1),(2,0,2),(2,1,1),(2,2,0)]
    # Rows are monomials, columns are (x-z)^i(y-z)^(4-i), i=0..4.
    M=[[sum(comb(i,a)*comb(4-i,b)*(-1)**(4-a-b)
            for a in range(i+1) for b in range(5-i)
            if (a,b,4-a-b)==e) for i in range(5)] for e in E]
    assert all(M[1][i]+M[2][i]+M[4][i]==0 for i in range(5))
    total=0
    for p in (5,7,11,13):
        assert rank(M,p)==5
        # Every element of the hyperplane is covered after normalizing F=1.
        for A,D in product(range(1,p),repeat=2):
            for B,C in product(range(p),repeat=2):
                F=1;E0=(-B-C)%p
                triples=[(F,E0,D),(F,C,A),(D,B,A)]
                # For c + b*t + a*t^2 to have all roots at 1 over the closure,
                # it must be c*(t-1)^2, with c!=0.
                assert any(a!=c or (b+2*c)%p for c,b,a in triples)
                total+=1
    print('normalized local quartics in the invariant hyperplane',total,'PASS')


def kernel_checks():
    total=0
    for p in (5,7):
        for s in (p,p+1):
            # Sparse exact elimination would be larger for p=7; here verify
            # Wilson's integer diagonal-index counts, not direct matrix ranks.
            for d in range(p):
                null=sum(comb(2*s,i)-(comb(2*s,i-1) if i else 0)
                         for i in range(d+1) if (d+1-i)%p==0)
                assert null==int(d==p-1)
                total+=1
    print('Wilson diagonal nullity cases',total,'PASS')


if __name__=='__main__':
    count_patterns();local_quartic();kernel_checks()
