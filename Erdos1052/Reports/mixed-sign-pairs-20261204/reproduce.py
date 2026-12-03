#!/usr/bin/env python3
"""Independent exact modular controls for the new signed-pair formulas."""
from itertools import combinations, product
from math import isqrt, prod
from random import Random
import json

def vp(n):
    assert n
    k=0
    while n%5==0:n//=5;k+=1
    return k

def chi(f):return 1 if f%8 in (1,7) else -1

def n(f,M):return (pow(2,f,M)-chi(f)*pow(2,(f+1)//2,M)+1)%M

def z(f,M):
    x=(pow(4,f,5*M)+1)%(5*M)
    assert x%5==0
    return x//5

def diff(f,ps,M,fn):
    if not ps:return fn(f,M)
    q,*rest=ps
    return diff(f,rest,M,fn)*pow(diff(f//q,rest,M,fn),-1,M)%M

ps=[q for q in range(3,3001,2) if q!=5 and all(q%p for p in range(3,isqrt(q)+1,2))]
p1=[q for q in ps if q%4==1];p3=[q for q in ps if q%4==3]
rng=Random(1052);mixed=odd=0
for _ in range(4000):
    q=rng.choice(p3);j=rng.randint(1,6)
    fs=[(r,rng.randint(1,5)) for r in rng.sample(p1,rng.randint(1,5))]
    g=prod(r**m for r,m in fs);phi=prod((r-1)*r**(m-1) for r,m in fs)
    u=vp(phi);M=5**(u+vp(q-1)+3);d=q**j*g
    P=[q]+[r for r,m in fs];B=diff(d,P,M,n);Q=diff(d,P,M,z);D=Q*pow(B,-1,M)%M
    assert vp(B-1)==vp(D-1)==u+1 and vp(Q-1)==u+vp(q-1)+1
    x=q**(j-1)*phi//5**u
    assert 2*((B-1)//5**(u+1))%5==(x if j%2 else -q*x)%5
    assert 2*((D-1)//5**(u+1))%5==(-q*x if j%2 else x)%5
    mixed+=1;odd+=u%2==0
both3=forced=0
for q,r in combinations(p3[:120],2):
    M=25;B=diff(q*r,[q,r],M,n);Q=diff(q*r,[q,r],M,z);D=Q*pow(B,-1,M)%M
    assert B==(1-5*(q*r-1)*pow(2,-1,M))*pow(169,-1,M)%M
    if {q%5,r%5}=={1,2}:
        assert (B,D)==(19,4);forced+=1
    both3+=1
# Exact 5-adic digit lifting, using the charged sign directly.
def C(f,M):
    a=(pow(2,f,5*M)+chi(f)*pow(2,(f+1)//2,5*M)+1)%(5*M)
    assert a%5==0
    return a//5
lifts={}
for c in (1,3):
    x=c;L=8;rows=[]
    for h in range(1,16):
        m=5**h;v=[x+k*L for k in range(5) if C(x+k*L,m)==m-1]
        assert len(v)==1;x=v[0];L*=5
        rows.append([h,x,L])
    lifts[c]=rows
assert lifts[1][3]==[4,3649,5000] and lifts[3][3]==[4,67,5000]
# The exact count of edges and product identity for abstract bad subsets.
checks=0
for r in range(1,11):
    qs=ps[:r];A=set(qs)
    for flags in product((0,1),repeat=r):
        S={q for q,b in zip(qs,flags) if b};b=len(S)
        E=[q*p for q,p in combinations(qs,2) if q in S or p in S]
        B=prod(S);R=prod(A-S)
        assert len(E)==b*(r-b)+b*(b-1)//2
        assert prod(E)==B**(r-1)*R**b
        if b and r>=2:assert prod(E)>=B
        checks+=1
print(json.dumps(dict(mixed=mixed,odd_signed_valuation=odd,both3=both3,both3_forced=forced,allocation=checks,branch_lifts=lifts),sort_keys=True,indent=2))
