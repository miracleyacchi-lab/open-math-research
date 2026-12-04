#!/usr/bin/env python3
"""Independent rational-polynomial and balanced-path checks."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod
from random import Random
import json
import sympy as sp

@lru_cache(None)
def weak_compositions(n,k):
    if k==1:return ((n,),)
    return tuple((i,)+t for i in range(n+1) for t in weak_compositions(n-i,k-1))

# Exact maximal product among B path slots including zero-length slots.
path_checks=0
for B in range(1,8):
    for N in range(16):
        vals=[prod(1+x for x in t) for t in weak_compositions(N,B)]
        q,r=divmod(N,B)
        assert max(vals)==(q+1)**(B-r)*(q+2)**r
        assert max(vals)*B**B<=(B+N)**B
        path_checks+=len(vals)
weak_compositions.cache_clear()

charge_checks=0
for Y in range(1,15):
    for B in range(1,Y+1):
        vals=[prod(2**(w+1)+1 for w in t) for t in weak_compositions(Y-B,B)]
        assert max(vals)<=3**Y
        charge_checks+=len(vals)
weak_compositions.cache_clear()

x=sp.Symbol('x');rng=Random(5201);poly_checks=0;negative=0
for _ in range(150):
    N=rng.randrange(1,9);H=rng.randrange(2,12);children=[[] for _ in range(N)]
    for i in range(N-1):
        if rng.randrange(3):children[rng.randrange(i+1,N)].append(i)
    fs=[];labels=[];E=D=W=0;ws=[]
    for ch in children:
        h=rng.randrange(0,13);w=rng.randrange(1,4);j=(2*h+H)//(2*H);d=h-j*H
        fs.append(sp.Poly(sp.Rational(5)**d*2**w*x**j*prod(fs[i].as_expr() for i in ch)-1,x))
        labels.append(5**h*2**w*prod(labels[i] for i in ch)-1)
        assert fs[-1].eval(5**H)==labels[-1]
        E+=max(0,-d);D+=abs(d);W+=w;ws.append(w);negative+=d<0
    nonroots={i for ch in children for i in ch};P=sp.Poly(5**E*prod(fs[i].as_expr() for i in range(N) if i not in nonroots),x)
    assert all(c.q==1 for c in P.all_coeffs())
    assert sum(abs(c) for c in P.all_coeffs())<=5**D*prod(2**w+1 for w in ws)<=5**D*3**W
    poly_checks+=1

# Compare threshold coefficients via rational powers, independent of packet construction.
constants=[]
for s,H0,r,t,extra in [(3,200,F(1,20),F(9,2),F(6,200)),(2,400,F(1,10),F(15,4),F(6,400)),(1,250,F(1,4),F(17,6),F(6,250)),(1,1024,F(1,4),F(17,6),F(1,32)+F(7,1024))]:
    b=r+F(1,H0)
    assert (3*b+1)**t.denominator<2**t.numerator*b**t.denominator
    score=s*(r+b*t+extra);assert score<1;constants.append(str(score))
# Five-source caps: H < 2(R*+1), H < 3(R*+2), H < R*+sqrt(H)/2+2.
assert 3**10<5**7
assert F(2,3)*6+2==6 and F(3,4)*24+6==24
# For H>=7, sqrt(H) <= H-4 follows from (H-4)^2>=H (increasing thereafter).
assert (7-4)**2>7
# Independent prime sieve and minimum residual ratios in relaxed examples.
prime=[True]*1001;prime[0]=prime[1]=False
for p in range(2,32):
    if prime[p]:
        for q in range(p*p,1001,p):prime[q]=False
relaxed=[]
for L in [20,50,100,250,1000]:
    hs=[p for p in range(3,L+1) if prime[p]];n=sum(hs)+len(hs);H=1
    while H*H<n:H+=1
    rs=[]
    for h in range(H,min(n,2*L)+1):
        cost=sum(min(x-(x//h)*h,(x//h+1)*h-x) for x in hs)+len(hs)
        assert 4*cost>h;rs.append(F(cost,h))
    if n>2*L:rs.append(F(1))
    relaxed.append([L,str(min(rs))])
print(json.dumps(dict(path_compositions=path_checks,charge_compositions=charge_checks,rational_polynomials=poly_checks,negative_offsets=negative,critical_ratios=constants,relaxed_minima=relaxed),indent=2))
