#!/usr/bin/env python3
"""Exact finite regressions for aggregate affine bounds; not a proof of H2."""
from fractions import Fraction as Q
from math import isqrt,prod,gcd
from functools import lru_cache
from random import Random
import json
import sympy as sp

@lru_cache(None)
def factors(n): return {int(p):int(v) for p,v in sp.factorint(n).items()}
def phi(d): return prod((p-1)*p**(j-1) for p,j in factors(d).items())
@lru_cache(None)
def cyc(b,d):
    z=2**(b*d)+1
    for k in sp.divisors(d)[:-1]:
        x=cyc(b,int(k)); assert z%x==0; z//=x
    return z

def valuations(n):
    h=w=0
    while n%2==0:n//=2;h+=1
    while n%5==0:n//=5;w+=1
    return h,w,n

def cutoff(C):
    j=C.bit_length()+(8*(C.bit_length()+1)).bit_length()
    assert C*(2*j+1)<=2**j
    assert 2**j<=32*C*(C.bit_length()+1)
    return 2**j

def check_affine():
    tested=hits=0
    for C in range(1,33):
      for D in range(1,2*C+1):
        L=max(1,(max(C,D)-1).bit_length())
        for h in range(1,17):
          p=C*2**h-D
          if p<=1:continue
          for n in range(1,65):
            tested+=1
            if pow(2,n,p)!=p-1:continue
            hits+=1
            assert h*h<=2*n*L+(2*L+4)*h
            assert h<=2*L+4+isqrt(2*n*L)
            assert p<2**(h+L)
    return tested,hits

def synthetic_tree(rng,k):
    # Node numbers are distinct identities, labels need not be prime.
    children=[[] for _ in range(k)]; h=[rng.randrange(2,9) for _ in range(k)]; w=[rng.randrange(4) for _ in range(k)]
    for i in range(1,k):children[rng.randrange(i)].append(i)
    def label(i,chosen=-1,value=0):
        return 2**(value if i==chosen else h[i])*5**w[i]*prod(label(j,chosen,value) for j in children[i])-1
    for v in range(k):
        z0=label(0,v,0);z1=label(0,v,1); C=z1-z0; D=C-z0
        L=1+sum(h)-h[v]+3*sum(w)
        assert 1<=D<=2*C and 1<=C<=2**L and D<=2**L
        assert label(0)==C*2**h[v]-D
        assert label(0,v,12)==C*2**12-D
    return k

def tree_checks():
    rng=Random(1204)
    return sum(synthetic_tree(rng,rng.randrange(1,16)) for _ in range(400))

def exact_forest(source):
    seen=set(); children={}; roots=[]
    def add(n):
        f=factors(n)
        assert prod(p**j for p,j in f.items())==n
        # All values in this test below 2^64; sympy isprime is deterministic there.
        assert all(p<2**64 and sp.isprime(p) for p in f)
        out=[]
        for p,j in f.items():
            if p in (2,5):continue
            if j!=1 or p in seen: raise ValueError('ordinary collision')
            seen.add(p);out.append(p);children[p]=add(p+1)
        return out
    try:roots=add(source)
    except ValueError:return None
    return roots,children

def check_actual():
    admissible=[]; packet_rows=[]; quotient_rows=[]
    for a in range(1,61):
        source=2**a+1; full=exact_forest(source)
        if full is None:continue
        roots,children=full
        if valuations(source)[1]>2:continue
        admissible.append(a); b=a&-a; u=a//b
        def tree(p):return [p]+[v for q in children[p] for v in tree(q)]
        def budget(rs):
            L=[]
            for p in rs:
                vs=tree(p); hs=[valuations(x+1)[0] for x in vs]; ws=[valuations(x+1)[1] for x in vs]
                L.append(1+sum(hs)-max(hs)+3*sum(ws))
            return len(rs),sum(L)
        for d in sp.divisors(u):
            n=b*int(d); D=b*phi(int(d)); k=len(factors(int(d))); A=cyc(b,int(d))
            rs=[p for p in roots if A%p==0]; r,B=budget(rs); C=14*(1+B)+2*r*B
            assert prod(rs)*5**valuations(A)[1]==A
            assert n<C*(2*k+1) and n<cutoff(C)
            packet_rows.append([a,int(d),n,r,B])
        for n0 in sp.divisors(u):
            n=b*int(n0)
            for d0 in sp.divisors(int(n0))[:-1]:
                d=b*int(d0); Qn=(2**n+1)//(2**d+1);rs=[p for p in roots if Qn%p==0];r,B=budget(rs)
                assert prod(rs)*5**valuations(Qn)[1]==Qn
                assert n<21*(1+B)+5*r*B
                quotient_rows.append([a,n,d,r,B])
    return admissible,packet_rows,quotient_rows

def cutoff_variable(M,p,q):
    j=1
    while not (2**((q-p)*j)>=M**q*(2*j+1)**q and 2**(q-p)*(2*j+1)**q>=(2*j+3)**q):j+=1
    return j

if __name__=='__main__':
    count,hits=check_affine(); trees=tree_checks(); norm=0; totient=0
    for b in (1,2,4,8):
      for d in range(1,402,2):
        D=b*phi(d);f=Q(cyc(b,d),2**D)
        assert Q(5,9)<=f<=Q(9,5);norm+=1
        k=len(factors(d));assert phi(d)**2*(2*k+1)>=d*d;totient+=1
    for C in range(1,10001):cutoff(C)
    examples=[]
    for M in (1,30,300,3000):
      for p,q in ((0,1),(1,4),(1,2),(3,4),(9,10),(99,100)):
        j=cutoff_variable(M,p,q)
        examples.append([M,p,q,j])
        for i in range(j,j+30):assert 2**((q-p)*i)>=M**q*(2*i+1)**q
    aa,pp,qq=check_actual()
    print(json.dumps(dict(affine_tests=count,affine_divisibilities=hits,arbitrary_vertex_checks=trees,normalizations=norm,totient_checks=totient,cutoff_checks=10000,variable_caps=examples,source_only_admissible=aa,packet_rows=pp,quotient_rows=qq),indent=2))
