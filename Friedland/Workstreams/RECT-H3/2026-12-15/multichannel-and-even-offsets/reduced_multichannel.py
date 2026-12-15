#!/usr/bin/env python3
"""Reduced multi-channel bilinear incidence certificates over F_1009. Not full tensor ranks."""
import itertools as it,json
from random import Random
P=1009

def rank(A):
    M=[row.copy() for row in A]
    n=0
    for j in range(len(M[0])):
        i=next((i for i in range(n,len(M)) if M[i][j]%P),None)
        if i is None:continue
        M[n],M[i]=M[i],M[n]
        t=pow(M[n][j],-1,P)
        for h in range(n+1,len(M)):
            c=M[h][j]*t%P
            if c:M[h]=[(a-c*b)%P for a,b in zip(M[h],M[n])]
        n+=1
    return n

def mon(m,d):return list(it.combinations_with_replacement(range(m),d))

def cert(a,s,u):
    alpha=a-1
    q=alpha-s
    f=u-4
    g=alpha-4
    b=alpha*u+s-alpha+1
    L=alpha*u+s
    E=2*b+a-3
    r=a*b-E
    c=r*L//E
    assert b<c<(a-1)*(b-1) and (a*b*c+L+c-1)//(L+c)==r
    assert 0<s<alpha and u<max(s+4,q)
    assert u>=6 and f*u>=alpha-1 and g>=3
    seed=20261215+a*10000+s*100+u
    gen=Random(seed)
    R=[[[gen.randrange(P) for i in range(s)] for j in range(f)] for h in range(g)]
    B=[[[gen.randrange(P) for i in range(q)] for j in range(u)] for h in range(g)]
    matrices=[[[sum(R[h][j][x]*B[h][t][y] for h in range(g))%P for y in range(q)] for x in range(s)] for j in range(f) for t in range(u)]
    for d,e in [(1,1),(1,2),(2,1),(2,2),(1,3),(3,1)]:
        target=list(it.product(mon(s,d),mon(q,e)))
        if len(matrices)*len(mon(s,d-1))*len(mon(q,e-1))<len(target):continue
        idx={z:i for i,z in enumerate(target)}
        rows=[]
        for C,mx,my in it.product(matrices,mon(s,d-1),mon(q,e-1)):
            row=[0]*len(target)
            for x,y in it.product(range(s),range(q)):
                i=idx[(tuple(sorted(mx+(x,))),tuple(sorted(my+(y,))))]
                row[i]=C[x][y]
            rows.append(row)
        if rank(rows)==len(target):
            # Every monomial of bidegree d,e belongs to the ideal;
            # there is no pair of nonzero vectors even over the algebraic closure.
            return dict(a=a,b=b,c=c,s=s,u=u,seed=seed,degree=[d,e],rank=len(target),rows=len(rows))
    raise AssertionError((a,s,u))

rows=[cert(*x) for x in [(8,3,6),(8,4,6),(9,4,6),(10,6,6),(11,5,6),(12,6,7)]]
assert any(row['degree']!=[1,1] for row in rows)
print(json.dumps(dict(status='PASS',prime=P,count=len(rows),rows=rows)))
