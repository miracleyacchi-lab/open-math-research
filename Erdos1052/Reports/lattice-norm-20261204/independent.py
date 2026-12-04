#!/usr/bin/env python3
"""Independent symbolic checks of path norm and exact integer cutoffs."""
from random import Random
from fractions import Fraction as F
from math import prod,ceil
from itertools import product
import sympy as sp
import json
r=Random(10522026); x=sp.Symbol('x'); polynomials=0; roots=0
# Separate implementation: symbolic expressions and chosen-child forest components.
for _ in range(120):
    b=r.choice((2,5));g=5 if b==2 else 2; H=r.randint(2,7); N=r.randint(1,7)
    ch=[[] for _ in range(N)]; parents={}
    for i in range(N-1):
        if r.randrange(3):p=r.randrange(i+1,N);ch[p].append(i);parents[i]=p
    rt=[i for i in range(N) if i not in parents]; f=[];u=[];m=[];E=R=0
    for i in range(N):
        h=r.randint(1 if b==2 else 0,2*H);w=r.randint(1 if b==5 else 0,2);j=(2*h+H)//(2*H);d=h-j*H
        f.append(sp.Rational(b)**d*g**w*x**j*prod(f[t] for t in ch[i])-1)
        m.append(b**max(0,d)*g**w);u.append(m[-1]*prod(u[t] for t in ch[i])+1);E+=max(0,-d);R+=abs(d)+3*w
    chosen={min(c):i for i,c in enumerate(ch) if c}; ls=[]
    for leaf in (i for i,c in enumerate(ch) if not c):
        n=1;v=leaf
        while v in chosen:v=chosen[v];n+=1
        ls.append(n)
    assert sum(ls)==N
    P=sp.Poly(b**E*prod(f[i] for i in rt),x);coeff=P.all_coeffs();assert all(t.is_Integer for t in coeff)
    G=prod(z+1 for z in ls)
    assert sum(abs(t) for t in coeff)<=b**R*G
    assert prod(u[i] for i in rt)<=prod(m)*G
    if P.degree()>0: assert P.count_roots(0,sp.oo)>0;roots+=1
    polynomials+=1
# Independently parse the recorded cap values and check endpoints and exact monotone ratios.
a=json.load(open('verification.json'));capchecks=0
for C,k,aa,tt,j in a['caps']:
    alpha,theta=F(aa),F(tt);p,b=(alpha-theta).as_integer_ratio();m=(8*(k+1))**k
    A=(2 if k==0 else 8)*m*(C+k+1);B=8+(C+2).bit_length();d=ceil(2/(alpha-theta))
    def test(t):
        if 2**(p*t)<(A*(t+B))**b:return False
        if k:
            u,v=(2*alpha-1).as_integer_ratio()
            if 2**(u*t)<(8*m*m*(C+1))**v:return False
        return True
    assert j>=d and test(j) and (j==d or not test(j-1))
    assert 2**p*(j+B)**b>(j+B+1)**b
    capchecks+=1
print(json.dumps(dict(symbolic_polynomials=polynomials,positive_root_controls=roots,cap_endpoints=capchecks),indent=2))
