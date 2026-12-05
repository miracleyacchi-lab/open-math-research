"""Exact checks of localized carry norms and arbitrary-cofactor clipping.
Local source closures and known balances are not original H2 solutions.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import prod
from random import Random
import json
import sympy as sp

z = sp.Symbol('z')
rng = Random(105220261205)
C = Counter()

@lru_cache(None)
def tree(p):
    fac = sp.factorint(p+1)
    h, w = int(fac.pop(2,0)), int(fac.pop(5,0))
    if any(k != 1 for k in fac.values()):
        raise ValueError('repeated ordinary supply')
    return (p,h,w,tuple(tree(int(u)) for u in sorted(fac)))

def nodes(t):
    yield t
    for u in t[3]:
        yield from nodes(u)

@lru_cache(None)
def poly(t,b):
    p,h,w,ch = t
    own,cross = (h,w) if b==2 else (w,h)
    P = sp.Poly((7-b)**cross*z**own,z)
    for u in ch:
        P *= poly(u,b)
    return P-1

@lru_cache(None)
def ideals(t,b):
    # Positive weights of all ancestor-closed ideals, grouped by degree.
    p,h,w,ch = t
    own,cross = (h,w) if b==2 else (w,h)
    A = Counter({own:(7-b)**cross})
    for u in ch:
        B = Counter()
        for d,x in A.items():
            for e,y in ideals(u,b).items():
                B[d+e] += x*y
        A = B
    A[0] += 1
    return A

def elig(t,b,T,s=0):
    p,h,w,ch = t
    own,cross = (h,w) if b==2 else (w,h)
    s += own
    if s >= T:
        return []
    return [cross]+[v for u in ch for v in elig(u,b,T,s)]

def norm(P,T):
    return sum(abs(int(v)) for (j,),v in P.terms() if j<T)

def test_source(b,n,m,roots):
    # Source identity with one optional odd-quotient denominator.
    Q = b**n+1 if m==0 else (b**n+1)//(b**m+1)
    assert m==0 or (n%m==0 and (n//m)%2==1 and n>m)
    F = prod((Fraction(v[0]+1,v[0]) for t in roots for v in nodes(t)),start=Fraction(1))
    assert F<2
    N=len(roots)
    # Exhaust every root subset on these small local fixtures.
    assert N<=10
    Rall=prod(t[0] for t in roots)
    assert Q%Rall==0
    c0=Q//Rall
    all_bounds={T:None for T in range(1,n+1)}
    A=sp.Poly(1 if not m else 1+z**m,z)
    for mask in range(1<<N):
        ts=tuple(t for i,t in enumerate(roots) if mask>>i&1)
        co=Q//prod(t[0] for t in ts)
        if co<=1:continue
        P=sp.Poly(1,z)
        for t in ts:P*=poly(t,b)
        S=A*P
        R=co*S-sp.Poly(z**n+1,z)
        assert R.eval(b)==0 and R.degree()==n and R.nth(n)==-1
        C['cofactor_subsets']+=1
        support=sorted((j,int(v)) for (j,),v in R.terms())
        assert support[0][0]==0
        carry=[];pref=0;lhs=0;rho_lhs=0;prefix_norm=0
        for i,((d,v),(dn,_)) in enumerate(zip(support,support[1:])):
            pref+=v*b**d;prefix_norm+=abs(v)
            t,rem=divmod(pref,b**dn);assert rem==0 and t!=0
            rho=(-pow(pow(b,dn,co),-1,co))%co
            assert t%co==rho
            rho=min(rho,co-rho);assert rho>=1
            cost=b**(dn-d)-1
            lhs+=cost*abs(t);rho_lhs+=cost*rho
            assert lhs+abs(t)<=prefix_norm<=1+co*norm(S,dn)
            assert rho_lhs+rho<=1+co*norm(S,dn)
            C['carry_prefix_checks']+=1
            for T in range(d+1,dn+1):
                L=norm(S,T)
                assert (b-1)*T<=co*L
                # Integer form of AM-GM: b^T*s^s <= (s+co*L)^s.
                s=i+1
                assert b**T*s**s <= (s+co*L)**s
                # Product truncated norms, each exact and eligible majorant.
                dT=1+int(bool(m) and T>m)
                prod_norm=prod(norm(poly(u,b),T) for u in ts)
                maj=prod(1+(7-b)**v for u in ts for v in elig(u,b,T))
                assert L<=dT*prod_norm<=dT*maj
                C['threshold_checks']+=1
                val=co*prod_norm*dT
                if all_bounds[T] is None or val<all_bounds[T]:all_bounds[T]=val
    for T,val in all_bounds.items():
        dT=1+int(bool(m) and T>m)
        ls=[norm(poly(t,b),T) for t in roots]
        clipped=c0*prod(min(t[0],l) for t,l in zip(roots,ls))*dT
        if c0==1 and all(l<t[0] for t,l in zip(roots,ls)):
            # Must omit at least one root to retain C>1.
            clipped*=min(Fraction(t[0],l) for t,l in zip(roots,ls))
        assert val==clipped and (b-1)*T<=clipped
        if b==5 and m==0 and c0==2:
            y=sum(sum(elig(t,b,T)) for t in roots)
            assert 2*T<=3**y
            assert 2*T<=prod(min(t[0],3**sum(elig(t,b,T))) for t in roots)
            C['five_early_cross_checks']+=1
        # Independently minimize the coarse eligible-vertex majorant over subsets.
        ms=[prod(1+(7-b)**v for v in elig(t,b,T)) for t in roots]
        mc=c0*prod(min(t[0],u) for t,u in zip(roots,ms))*dT
        if c0==1 and all(u<t[0] for t,u in zip(roots,ms)):
            mc*=min(Fraction(t[0],u) for t,u in zip(roots,ms))
        coarse=[]
        for mask in range(1<<N):
            kept=[i for i in range(N) if mask>>i&1]
            co=Q//prod(roots[i][0] for i in kept)
            if co>1:coarse.append(co*dT*prod(ms[i] for i in kept))
        assert min(coarse)==mc and clipped<=mc
        if c0>1 and mc<c0*dT*prod(ms):
            C['strict_majorant_clipping']+=1
        C['clipping_checks']+=1
    C['local_source_packets']+=1

def source_roots(b,n,m=0):
    Q=b**n+1 if not m else (b**n+1)//(b**m+1)
    v=Q
    while v%(7-b)==0:v//=7-b
    f=sp.factorint(v)
    if any(x!=1 for x in f.values()) or len(f)>10 or max(f,default=1)>10**8:return None
    try:ts=tuple(tree(int(p)) for p in sorted(f))
    except ValueError:return None
    ps=[v[0] for t in ts for v in nodes(t)]
    if len(ps)!=len(set(ps)) or prod(p+1 for p in ps)>=2*prod(ps):return None
    return ts

for b in (2,5):
    for n in range(1,25):
        for m in [0]+[d for d in range(1,n) if n%d==0 and (n//d)%2==1]:
            ts=source_roots(b,n,m)
            if ts is None:continue
            test_source(b,n,m,ts)
            C['quotient_packets' if m else 'full_packets']+=1

# Independent coefficient-majorant check on actual local trees, no source premise.
for p0 in sp.primerange(3,2200):
    p=int(p0)
    if p==5:continue
    try:t=tree(p)
    except ValueError:continue
    ps=[v[0] for v in nodes(t)]
    if len(ps)!=len(set(ps)) or prod(v+1 for v in ps)>=2*prod(ps):continue
    for b in (2,5):
        P=poly(t,b)
        for T in range(1,P.degree()+3):
            W=sum(v for j,v in ideals(t,b).items() if j<T)
            L=prod(1+(7-b)**v for v in elig(t,b,T))
            assert norm(P,T)<=W<=L
            C['independent_ideal_majorant_checks']+=1

# Three known complete exact balances, outside H2. Check disjointness and equation.
for a,e,N in [(2,1,60),(6,1,87360),(18,4,146361946186458562560000)]:
    ts2=source_roots(2,a);ts5=source_roots(5,e)
    ps=[v[0] for t in ts2+ts5 for v in nodes(t)]
    assert len(ps)==len(set(ps)) and 2**a*5**e*prod(ps)==N
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in ps)==2**(a+1)*5**e*prod(ps)
    C['known_E_controls']+=1

print(json.dumps(dict(sorted(C.items())),indent=2))
