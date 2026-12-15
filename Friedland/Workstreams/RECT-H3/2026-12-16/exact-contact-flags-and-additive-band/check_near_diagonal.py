#!/usr/bin/env python3
"""Finite exact arithmetic replay of the routing budget, not geometric rank."""
from collections import Counter
def ceil(x,y): return (x+y-1)//y
def verify(a,b,t):
    c=a+b-2+t
    R=ceil(a*b*c,a+b-2+c)
    wide=2*b>(a*t-1)*(2*a-4+t)
    if not wide and not (R==ceil(a*(2*b+t),4) and b>=3*t+8): return None
    assert R==ceil(a*(2*b+t),4)
    m,y=divmod(2*b+t,4)
    h=ceil(a*y,4)
    D=2*m-b
    assert R==a*m+h and D>=-1
    if D>=0:
        u=[(i+1)*h//a-i*h//a for i in range(a)]
        owners=[m+x for x in u]
        assert sum(owners)==R
        for i in range(a):
            j=(i+1)%a
            g=(i+3)%a
            prev=(g-1)%a
            d=owners[i]+owners[j]-b
            K=b-owners[g]
            demand=max(0,K*(c-owners[prev]-owners[g])-(R-owners[prev]-owners[g]))
            assert sum(u[(i+s)%a] for s in range(4))>=y
            assert d>=0 and demand<=m*d and d<=K-1
            assert min(owners)>=K and owners[i]-K>=d-1
            if owners[i]==K and demand: assert d==1 and demand<=m-1
        return ("nonnegative", D, y)
    l=a-h
    assert t==1 and b%2 and 1<=l<=m-1
    owners=[x for _ in range(l) for x in (m,m+1,m+1,m+1)] + [m+1]*(a-4*l)
    assert len(owners)==a and sum(owners)==R
    req=[max(0,(b-owners[g])*(c-owners[g-1]-owners[g])-(R-owners[g-1]-owners[g])) for g in range(a)]
    got=[0]*a
    for j in range(l):
        i=4*j+1
        nextlow=4*((j+1)%l)
        assert owners[i]+owners[i+1]-b==1 and owners[i+1]+owners[i+2]-b==1
        assert nextlow not in {i,i+1,i+2}
        x=max(0,m-h+1)
        assert m+1-l-x>=2
        got[nextlow]+=m+l
        got[i]+=x
    assert req==got
    return ("negative",D,y)
cnt=Counter()
for a in range(4,31):
    for b in range(a,161):
        for t in range(1,21):
            c=a+b-2+t
            if not b<c<(a-1)*(b-1): continue
            ans=verify(a,b,t)
            if ans: cnt[ans[0]]+=1
for k,v in sorted(cnt.items()): print(k,v)
