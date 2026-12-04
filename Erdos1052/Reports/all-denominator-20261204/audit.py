#!/usr/bin/env python3
"""Exact rational/integer regressions; not an exhaustive H2 search."""
from fractions import Fraction as F
from math import prod, gcd, isqrt
from functools import lru_cache
import json, random
import sympy as sp
Z=sp.Symbol('Z')
@lru_cache(None)
def divmu(m):
    return tuple((int(v),int(sp.mobius(m//v))) for v in sp.divisors(m) if sp.mobius(m//v))
def chi(v): return (-1)**((v*v-1)//8)
def signed_f(v,side):
    return F(1)+side*chi(v)*F(1,2**((v-1)//2))+F(1,2**v)
def norm_split(n0,m,side):
    return prod((signed_f(n0*v,side)**mu for v,mu in divmu(m)), start=F(1))
def norm_nonsplit(k,m):
    return prod(((1+F(1,2**(k*v)))**mu for v,mu in divmu(m)),start=F(1))
F7=F(56,45); F31=F(256,243); F127=F(64,63); tail=F(3072,3071)
Fno7=F31*F127*tail; Fpure=F7*Fno7; F3no7=F(8,5)*Fno7
assert Fpure < F(4,3)
assert F(7,4)*Fno7 < 2
assert F(33808,32767)*F3no7 < 2
assert F(266272,262143)<F(320,313)
assert F(205,48)<5
assert F(533,192)==F(13,8)*F(41,32)*F(4,3)
assert F(31,24)==F(41,32)*F(124,123)
assert F(7,4)==F(13,8)*F(14,13)
assert F(205,48)==F(5,2)*F(41,32)*F(4,3)
assert F(64,15)==F(5,2)*F(8,5)*F(16,15)
assert F(52,15)==2*F(13,8)*F(16,15)
assert F(384,2665)*64>1
# Fixed source obligations and elementary collisions, all primes proven by trial division.
def trialprime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
seeds=[(3,13),(5,41),(7,29),(9,109),(11,2113)]
for d,p in seeds:
    assert trialprime(p) and pow(2,2*d,p)==p-1
for p in [3,7,11,19,151,79,157,313]: assert trialprime(p)
assert 13+1==2*7 and 41+1==2*3*7
assert 29+1==2*3*5 and 109+1==2*5*11 and 11+1==4*3
assert 2113+1==2*7*151 and 151+1==8*19 and 19+1==4*5
assert 5**2+1==2*13 and 5**4+1==2*313
assert 313+1==2*157 and 157+1==2*79 and 79+1==16*5
assert F(314,313)*F(158,157)*F(80,79)==F(320,313)
assert F(14,13)*F(8,7)==F(16,13)
# Envelope controls independent of the polynomial calculations.
split_ct=nonsplit_ct=decomp_ct=0
max_split=(F(0),None)
for m in range(1,202,2):
    for n0 in [1,3,5,7,9,11,13,15]:
        if n0*m>1800: continue
        c=m//prod(int(p) for p in sp.factorint(m))
        k=n0*c
        for side in [-1,1]:
            v=norm_split(n0,m,side)
            assert F(384,2665)<=v<=F(80,9)
            if n0*m%15:
                assert v<=F(205,48)
                if v>max_split[0]: max_split=(v,(n0,m,side))
            if k==3: assert v<=F(7,4)
            if k==5: assert v<=F(31,24)
            if k>=7: assert v<=F(4,3)
            if k==11: assert v<=F(33808,32767)
            if k>=13: assert v<=F(266272,262143)
            split_ct+=1
    for k in [1,2,3,4,5,7,8,11]:
        v=norm_nonsplit(k,m)
        c=m//prod(int(p) for p in sp.factorint(m))
        assert v<=1+F(1,2**(k*c))
        nonsplit_ct+=1
    if m>1 and m%3 and m%5:
        for side in [-1,1]:
            q_m=norm_split(1,m,side)*2**int(sp.totient(m))
            q_3m=norm_split(1,3*m,side)*2**int(sp.totient(3*m))
            u=norm_split(3,m,side)*2**(3*int(sp.totient(m)))
            assert q_m.denominator==q_3m.denominator==u.denominator==1
            assert q_m>1 and u==q_m*q_3m
            decomp_ct+=1
# Independent factorization: compare actual irreducible polynomials and the envelope.
@lru_cache(None)
def factors(n,q):
    return tuple(sp.Poly(f,Z,domain=sp.ZZ) for f,k in sp.factor_list(Z**q+2**n,Z)[1] for _ in range(k))
fac_ct=eq_ct=0
for n in range(1,31):
    for q in range(1,19):
        for U in factors(n,q):
            D=U.degree(); assert n*D%q==0; N=n*D//q
            assert abs(int(U.eval(0)))==2**N
            assert U.set_modulus(2)==sp.Poly(Z**D,Z,modulus=2)
            assert U.eval(1)>0
            if n%4!=2 or q%4!=0:
                assert F(int(U.eval(1)),2**N)<=F(3,2)
            elif (n//2)%15:
                assert F(int(U.eval(1)),2**N)<=F(205,48)
            fac_ct+=1
# Complete genuine local prime trees (not necessarily two-source balances).
@lru_cache(None)
def tree(p):
    if p in (2,5): raise ValueError('hub')
    fs=sp.factorint(p+1)
    if any(k!=1 for r,k in fs.items() if r not in (2,5)): raise ValueError('multiplicity')
    children=tuple(tree(int(r)) for r in fs if r not in (2,5))
    nodes=[p]+[v for c in children for v in c[3]]
    if len(nodes)!=len(set(nodes)): raise ValueError('collision')
    return (int(fs.get(2,0)),int(fs.get(5,0)),children,tuple(nodes))
def mkpoly(T,marks):
    h,w,ch,ns=T
    j=marks.get(ns[0],0)
    f=sp.Integer(2**h*5**w)*Z**(-j)*prod((mkpoly(c,marks)[0] for c in ch),start=sp.Integer(1))-1
    return sp.expand(f),sum(marks.get(v,0) for v in ns)
def check(T,n,q,marks,require=False):
    h,w,ch,ns=T;p=ns[0]
    f,J=mkpoly(T,marks); P=sp.Poly(sp.expand(Z**J*f),Z,domain=sp.ZZ)
    assert P.eval(1)==p and P.set_modulus(2)==sp.Poly(Z**J,Z,modulus=2)
    H=sum(tree(v)[0] for v in ns); W=sum(tree(v)[1] for v in ns)
    U=next(u for u in factors(n,q) if int(u.eval(1))%p==0)
    D=U.degree();N=n*D//q
    zero=P.rem(U).is_zero
    assert not (H<=N and zero)
    assert not (U.eval(1)>p and zero)
    if require: assert not zero
    return zero,H==N,int(U.eval(1))==p,W
rng=random.Random(1052)
local_trees=trials=zeros=required=equal_height=equal_prime=charged=0
for n in range(1,37):
    for p in sp.factorint(2**n+1):
        p=int(p)
        if p in (2,5) or p>10**9: continue
        if int(sp.n_order(2,p))!=2*n: continue
        try: T=tree(p)
        except ValueError: continue
        ns=T[3]; H=sum(tree(v)[0] for v in ns);W=sum(tree(v)[1] for v in ns)
        abundance=prod((F(v+1,v) for v in ns),start=F(1))
        if abundance>=2: continue
        local_trees+=1
        if W==0 and 3 not in ns: assert abundance<=Fpure
        # Test exactly the local universal subcases without assuming a genuine full E.
        for q in [1,2,4,7,12,16,20]:
            for kind in [0,1]:
                marks={v:(q*tree(v)[0]+n//2)//n for v in ns} if kind==0 else {v:rng.randrange(0,5) for v in ns}
                good=(W>=1 and (n%4!=2 or (n//2)%15!=0)) or (W==0 and 3 not in ns and (n%4!=2 or q%4!=0))
                zero,eq,eqp,w=check(T,n,q,marks,good)
                trials+=1;zeros+=int(zero);required+=int(good);equal_height+=int(eq);equal_prime+=int(eqp);charged+=int(W>=1)
# Known local negative control retained.
assert check(tree(13),6,4,{13:1,7:2})[0]
# Deterministic all-q replacement: a full local-source denominator n is nonsplit.
for n in [6,10,14,18,22,26]:
    for p in sp.factorint(2**n+1):
        p=int(p)
        if p in (2,5) or p>10**9 or int(sp.n_order(2,p))!=2*n: continue
        try: T=tree(p)
        except ValueError: continue
        if prod((F(v+1,v) for v in T[3]),start=F(1))>=2: continue
        assert not check(T,n,n,{v:tree(v)[0] for v in T[3]})[0]
        eq_ct+=1
print(json.dumps({'split_envelopes':split_ct,'nonsplit_envelopes':nonsplit_ct,'exact_signed_decompositions':decomp_ct,'max_split_control':str(max_split[0]),'max_split_control_parameters':max_split[1],'irreducible_factor_checks':fac_ct,'local_trees':local_trees,'local_polynomial_checks':trials,'required_nonzero_controls':required,'zero_controls':zeros,'equal_height_controls':equal_height,'equal_prime_controls':equal_prime,'charged_controls':charged,'exact_replacement_controls':eq_ct,'known_n6_p13_q4_zero':True,'pure_3free_cap':str(Fpure),'pure_3_containing_no7_cap':str(F3no7),'scope':'Finite arithmetic and genuine LOCAL tree regressions, not H2 solutions or a universal proof.'},indent=2))
