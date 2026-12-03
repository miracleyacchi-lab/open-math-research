#!/usr/bin/env python3
"""Exact arithmetic regression checks, not a proof of transcendence theorems."""
from fractions import Fraction as F
from itertools import combinations
from math import prod, lcm
import json, random
import sympy as sp

rng=random.Random(202612030906)
counts={}
def add(key,n=1): counts[key]=counts.get(key,0)+n
# Affine error and exact source normalization: integer chains, not claimed prime.
for trial in range(500):
    k=rng.randint(2,8); r=rng.randrange(1,k)
    cs=list(range(7,7+2*k,2)); Bs=[]; As=[]; ps=[]; H=[]; T=[]
    for c in cs:
        b,a,p,h,t=1,0,c,0,0
        for _ in range(rng.randint(1,10)):
            hi,ti=rng.randint(1,12),rng.randint(0,4); m=2**hi*5**ti
            b,a,p,h,t=b*m,a*m+1,p*m-1,h+hi,t+ti
            assert 0<=a<b and p==c*b-a and b==2**h*5**t
            add('affine_steps')
        Bs.append(b); As.append(a); ps.append(p); H.append(h); T.append(t)
    B=lcm(*Bs); E=[a*(B//b) for a,b in zip(As,Bs)]
    xs=[F(a,b) for a,b in zip(As,Bs)]
    assert all(F(e,B)==x for e,x in zip(E,xs))
    assert max(E)-min(E)==B*(max(xs)-min(xs))
    # Choose rational source constants to plant the source identities for testing only.
    a0,e0=rng.randint(1,6),rng.randint(1,6)
    a,e=a0+sum(H),e0+sum(T)
    C2=F(2**a+1,prod(ps[:r])); C5=F(5**e+1,prod(ps[r:]))
    Z=F(2**sum(H[r:]),5**sum(T[:r]))
    L2,L5=F(1,prod(Bs[:r])),F(1,prod(Bs[r:]))
    f2=C2*prod((c-x for c,x in zip(cs[:r],xs[:r])),start=F(1))
    f5=C5*prod((c-x for c,x in zip(cs[r:],xs[r:])),start=F(1))
    assert f2==2**a0*Z+L2 and f5==5**e0/Z+L5
    K=F(2**a0*5**e0,1)/(C2*C5)
    assert prod((c-x for c,x in zip(cs,xs)),start=F(1))==K*(1+F(1,2**a))*(1+F(1,5**e))
    add('source_normalizations'); add('scaled_error_vectors')

# Exact polynomial remainder and AM-GM consequences, with rational inputs.
for trial in range(1500):
    k=rng.randint(2,9); q=rng.randint(10,1000)
    u=[F(rng.randint(-q+1,q-1),q) for _ in range(k)]
    eps=max(map(abs,u)); P=prod((1-x for x in u),start=F(1))
    err=P-(1-sum(u))
    assert abs(err)<=2**k*eps**2
    if trial<600:
        # choose small u with sum 0 and all 1-u>0
        u=[F(rng.randint(-100,100),1000*k) for _ in range(k-1)]
        u.append(-sum(u)); assert sum(u)==0 and all(x<1 for x in u)
        assert prod((1-x for x in u),start=F(1))<=1
        add('stationary_product')
    add('taylor_remainders')
# Uniform rational choices of epsilon give the needed strict power margins.
for k in range(2,41):
    for j in range(0,100):
        eta=F(j,100*(k+1)); gap=1-(k+1)*eta; base=1+(k-1)*eta
        eps=gap/(2*base); kap=(1-eta)/(1+eps)
        assert 0<eps<1 and (k+1)*eta<1
        assert 2*kap>1+(k-1)*eta
        assert 2*kap>1-eta
        add('exponent_margins')

# Resultants of rational-polynomial parametrizations. All polynomial data are fixed
# within each case. Do not confuse these examples with actual H2 solutions.
x,z,u,v=sp.symbols('x z u v')
records=[]
for r,s in [(1,1),(1,2),(2,1),(2,2),(2,3),(3,2),(3,3),(1,3),(3,1),(2,2)]:
    # positive degrees, some nonlinear parametrizations
    polys=[]
    for i in range(r+s):
        deg=2 if len(records)%3==2 and i==0 else 1
        polys.append([rng.randint(0,2)]+[rng.randint(1,3) for _ in range(deg)])
    cs=[7+2*i for i in range(r+s)]; C2,C5=3,7; A,D=4,25
    g=[sum(c*x**j for j,c in enumerate(row)) for row in polys]
    F2=sp.prod(cs[i]-g[i] for i in range(r))*C2
    F5=sp.prod(cs[i]-g[i] for i in range(r,r+s))*C5
    f=F2-A*z-u; h=z*(F5-v)-D
    # ordered Sylvester matrix, same convention for all degree orders
    fc=sp.Poly(f,x).all_coeffs(); hc=sp.Poly(h,x).all_coeffs(); nr=len(fc)-1; ns=len(hc)-1
    rows=[[0]*i+fc+[0]*(ns-1-i) for i in range(ns)]+[[0]*i+hc+[0]*(nr-1-i) for i in range(nr)]
    R=sp.Poly(sp.Matrix(rows).det(method='domain-ge'),z,u,v)
    assert not R.is_zero and R.as_expr().subs({u:0,v:0})!=0
    lv=sp.Poly(R.as_expr(),v)
    assert lv.degree()==nr and sp.expand(lv.LC()-fc[0]**ns*(-z)**nr)==0
    terms=[[list(exps),int(coef)] for exps,coef in R.terms()]
    records.append({'r':r,'s':s,'cs':cs,'polys':polys,'C2':C2,'C5':C5,'A':A,'D':D,'terms':terms})
    add('resultants'); add('resultant_nonzero_specializations',2)
print(json.dumps({'counts':counts,'resultants':records},sort_keys=True,indent=2))
