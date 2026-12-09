#!/usr/bin/env python3
"""Exact finite regressions; the general theorem is proved in PROOF.md."""
from itertools import combinations
from random import Random
from math import prod
from fractions import Fraction
from sympy import isprime

rng = Random(105220261209)

def transform(a,n,sign,mod):
    a=a[:]
    for i in range(n):
        bit=1<<i
        for j in range(0,1<<n,2*bit):
            for s in range(j,j+bit):
                a[s+bit]=(a[s+bit]+sign*a[s])%mod
    return a

def polynomial_checks():
    cnt=[0,0,0,0]
    for p,k,n,trials in [(5,1,9,48),(5,1,11,24),(5,2,12,12),(3,2,17,3)]:
        M=p**k; d=M-1
        for _ in range(trials):
            a=[0]*(1<<n)
            for j in range(1,k+1):
                for ids in combinations(range(n),j):
                    a[sum(1<<i for i in ids)]=p**(j-1)*rng.randrange(p**(k-j+1))
            f=transform(a,n,1,M)
            h=[int(x==0) for x in f]
            b=transform(h,n,-1,p)
            assert h[0]==1 and all(not x or s.bit_count()<=d for s,x in enumerate(b))
            cnt[0]+=1; cnt[1]+=len(h)
            if n>=2*d+1:
                assert any(h[s] and s.bit_count()%2 and n-s.bit_count()<=2*d+1 for s in range(len(h)))
                cnt[2]+=1
    for M in [3,5,9,25,125]:
        # M-1 positive and M-1 negative linear terms: zero implies even size.
        assert all((i-j)%M or (i+j)%2==0 for i in range(M) for j in range(M))
        cnt[3]+=M*M
    print('polynomial_profiles,boolean_evaluations,threshold_cases,sharpness_controls',*cnt)

# A leaf is a tuple (label,w,h,children,index); all other nodes index=None.
def leaf(p,w,h,i):
    assert p==2**w*5**h-1 and h>=1
    return (p,w,h,(),i)

def node(children,w,h):
    p=2**w*5**h*prod(t[0] for t in children)-1
    return (p,w,h,tuple(children),None)

def paths(t,sw=0,sh=0):
    p,w,h,ch,i=t
    if i is not None: yield i,sw+w,sh+h
    for q in ch: yield from paths(q,sw+w,sh+h)

def eval_tree(t,mask):
    p,w,h,ch,i=t
    if i is not None: return -1 if mask>>i&1 else p
    return 2**w*5**h*prod(eval_tree(q,mask) for q in ch)-1

def smooth(t):
    p,w,h,ch,i=t
    a=[smooth(q) for q in ch]
    return w+sum(x[0] for x in a),h+sum(x[1] for x in a),Fraction(p+1,p)*prod((x[2] for x in a),start=Fraction(1))

def combine(A,B,M):
    C={}
    for (a,pa),(na,ma) in A.items():
        for (b,pb),(nb,mb) in B.items():
            key=(a*b%M,pa^pb); val=(na+nb,ma|mb)
            if key not in C or C[key][0]<val[0]: C[key]=val
    return C

def dp(t,M):
    p,w,h,ch,i=t
    if i is not None: return {(p%M,0):(0,0),((-1)%M,1):(1,1<<i)}
    A={(1,0):(0,0)}
    for q in ch: A=combine(A,dp(q,M),M)
    C={}
    for (r,par),v in A.items():
        key=((pow(2,w,M)*pow(5,h,M)*r-1)%M,par)
        if key not in C or C[key][0]<v[0]: C[key]=v
    return C

def forest_check(roots,k):
    leaves=[x for t in roots for x in paths(t)]
    n=len(leaves); T=min(x[2] for x in leaves); S=min(x[1] for x in leaves)
    assert n>=2*5**k-1
    Q=prod(t[0] for t in roots); M=5**(T+k)
    A={(1,0):(0,0)}
    for t in roots: A=combine(A,dp(t,M),M)
    count,mask=A[(Q%M,1)]
    R=prod(eval_tree(t,mask) for t in roots)
    assert count==mask.bit_count() and count%2 and n-count<=2*5**k-1
    assert R<0 and (Q-R)%M==0 and (Q-R)%2**S==0
    a=[smooth(t) for t in roots]; W=sum(x[0] for x in a); H=sum(x[1] for x in a)
    F=prod((x[2] for x in a),start=Fraction(1)); assert Q*F==2**W*5**H
    return n,count,T,S

def forest_checks():
    P=sorted((p,w,h) for w in range(1,64) for h in range(1,28) if 1000<(p:=2**w*5**h-1)<2**64 and isprime(p))
    assert len({p for p,w,h in P})==len(P)==71
    real=[]; synthetic=[]; coef=0
    for n,k in [(9,1),(15,1),(49,2),(71,2)]:
        roots=[leaf(*x,i) for i,x in enumerate(P[:n])]
        assert prod((Fraction(t[0]+1,t[0]) for t in roots),start=Fraction(1))<2
        real.append(forest_check(roots,k))
    for n,k in [(9,1),(11,1),(17,1),(49,2),(60,2),(71,2)]:
        L=[leaf(*x,i) for i,x in enumerate(P[:n])]
        roots=[node(L[i:i+4],1+(i%3),1+(i%2)) for i in range(0,n,4)]
        roots=[node(roots[i:i+3],2,1) for i in range(0,len(roots),3)]
        synthetic.append(forest_check(roots,k))
        if n<=11:
            Q=prod(t[0] for t in roots); T=min(z[2] for t in roots for z in paths(t))
            a=[prod(eval_tree(t,s) for t in roots)-Q for s in range(1<<n)]
            # Exact integer Mobius transform, no modular truncation.
            for i in range(n):
                for s in range(1<<n):
                    if s>>i&1: a[s]-=a[s^(1<<i)]
            assert not a[0]
            for s,x in enumerate(a[1:],1):
                assert x%5**(T+s.bit_count()-1)==0
                coef+=1
    print('prime_leaf_forests',real)
    print('synthetic_shared_ancestor_forests',synthetic)
    print('exact_multilinear_coefficient_controls',coef)

if __name__=='__main__':
    polynomial_checks(); forest_checks(); print('PASS')
