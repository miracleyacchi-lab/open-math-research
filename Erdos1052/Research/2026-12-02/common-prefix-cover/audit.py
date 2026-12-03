#!/usr/bin/env python3
"""Exact checks of the finite-product gap and common-prefix covering theorem.
No external packages or network. These are regressions, not a proof of H2.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import prod
import json, random

def product(qs):
    r=F(1)
    for q in qs:r*=F(q+1,q)
    return r

def delta(N):
    assert N>=1
    return F(1,2*(5*N)**((1<<N)-1))

def c(m): return 2*(m+1)**2+8*(m+1)+12

def cutoff(K):
    N=K+1;D=(5*N)**((1<<N)-1)
    m=max(2,D.bit_length())
    while (1<<m)<=4*D*c(m):m+=1
    assert F(2*c(m),1<<m)<delta(N)
    return m

def test_gap(qs,N):
    val=product(qs)
    if val>=2:return False
    assert 2-val>=delta(N)
    # Construct the proof's denominator-control chain.
    Dj=1;prefix=F(1)
    for j,p in enumerate(sorted(qs)):
        assert Dj<=(5*N)**((1<<j)-1)
        assert 2-prefix>=F(1,Dj)
        if p> N+4*N*Dj:
            assert 2-val>F(1,2*Dj)>=delta(N)
            break
        Dj*=p;prefix*=F(p+1,p)
    else:
        assert 2-val>=F(1,Dj)>=delta(N)
    return True

def geometric_tail(m):
    # Sum 4/(2^h 5^t) over all smooth labels 2^h5^t>2^m,
    # extending to infinitely many h and t by exact geometric summation.
    B=1<<m;v=F(0);t=0;five=1
    while 2*five<=B:
        h=1
        while (1<<h)*five<=B:h+=1
        v+=F(8,(1<<h)*five)
        t+=1;five*=5
    return v+F(5,five)

def factor(n):
    out={};p=2
    while p*p<=n:
        while n%p==0:out[p]=out.get(p,0)+1;n//=p
        p=3 if p==2 else p+2
    if n>1:out[n]=out.get(n,0)+1
    return out

def known_controls():
    rows=[]
    for a,e,P in [(2,1,[3]),(6,1,[3,7,13]),(18,4,[3,7,11,13,19,37,79,109,157,313])]:
        parts=[1<<a,5**e,*P];n=prod(parts)
        assert product(parts)==2
        hsum=sum(((p+1)&-(p+1)).bit_length()-1 for p in P)
        assert hsum==a
        D=1;Fj=F(1);N=len(parts)
        for q in sorted(parts):
            assert q<=3*N*D;D*=q;Fj*=F(q+1,q)
        assert D==n and n<=(3*N)**((1<<N)-1)
        for m in range(2,20):
            B=1<<m
            assert sum((F(1,p) for p in P if p>B),F(0))<=F(c(m)-2,B)
        rows.append({'a':a,'e':e,'n':str(n),'ordinary_count':len(P)})
    return rows

if __name__=='__main__':
    count=0
    for N in range(1,7):
        for qs in combinations_with_replacement(range(3,24,2),N):
            count+=test_gap(qs,N)
    rng=random.Random(1052);random_count=0
    for i in range(1000):
        N=rng.randrange(1,13)
        qs=[(1<<rng.randrange(2,160))+2*rng.randrange(0,11)+1 for j in range(N)]
        random_count+=test_gap(qs,N)
    for m in range(2,161):
        B=1<<m
        assert geometric_tail(m)<F(8*(m+1)+10,B)
    rows=[{'K':K,'m':cutoff(K),'D_bits':((5*(K+1))**((1<<(K+1))-1)).bit_length()} for K in range(13)]
    print(json.dumps({'status':'COMMON_PREFIX_GAP_CONTROLS_OK','small_product_cases_below_2':count,'large_product_cases_below_2':random_count,'geometric_tail_rows':159,'cutoffs':rows,'known_outside_H2':known_controls()},indent=2))
