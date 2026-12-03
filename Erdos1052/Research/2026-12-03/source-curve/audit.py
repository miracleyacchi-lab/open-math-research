#!/usr/bin/env python3
"""Exact arithmetic regression only; not a proof of Matveev or H2."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod
import random, json

def val(n,p):
    k=0
    while n%p==0:
        n//=p; k+=1
    return k

def factors(n):
    fs=[]; d=2
    while d*d<=n:
        if n%d==0:
            fs.append(d)
            while n%d==0: n//=d
        d+=1 if d==2 else 2
    if n>1: fs.append(n)
    return fs

def closure(src):
    seen=set(); todo=[p for p in factors(src) if p not in (2,5)]
    while todo:
        p=todo.pop()
        if p not in seen:
            seen.add(p)
            todo.extend(q for q in factors(p+1) if q not in (2,5))
    return seen

def abundance(S):
    return prod((Q(p+1,p) for p in S), start=Q(1))

def peval(P,u,v):
    return sum((c*u**i*v**j for (i,j),c in P.items()),Q(0))

def specialize(P,d):
    Qc={}
    for (i,j),c in P.items():
        k=d+i-j
        Qc[k]=Qc.get(k,0)+2**j*c
    return {k:c for k,c in Qc.items() if c}

def strip_hyperbola(P):
    """Return quotient and remainder for division by u*v-2, exact integers."""
    q={}; r={}
    for (i,j),c in P.items():
        while i and j:
            key=(i-1,j-1); q[key]=q.get(key,0)+c
            i-=1; j-=1; c*=2
        r[i,j]=r.get((i,j),0)+c
    return ({k:c for k,c in q.items() if c}, {k:c for k,c in r.items() if c})

def reconstruction(q,r):
    out=r.copy()
    for (i,j),c in q.items():
        out[i+1,j+1]=out.get((i+1,j+1),0)+c
        out[i,j]=out.get((i,j),0)-2*c
    return {k:c for k,c in out.items() if c}

controls=[]
for a,e in [(2,1),(6,1),(18,4)]:
    S2,S5=closure(2**a+1),closure(5**e+1)
    assert not S2&S5
    P=S2|S5
    n=2**a*5**e*prod(P)
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2*n
    X=val(2**a+1,5)+sum(val(p+1,5) for p in S2)
    Y=sum(val(p+1,2) for p in S5)
    z=Q(5**X,2**Y); w=2/z
    u,v=abundance(S2),abundance(S5)
    assert u*(1+Q(1,2**a))==z and v*(1+Q(1,5**e))==w
    assert 1<z<2 and X<=e and Y<=a and len(S5)<=Y
    assert 0<z-u<4*Q(1,5**X) and 0<w-v<2*Q(1,5**X)
    controls.append(dict(a=a,e=e,n=n,X=X,Y=Y,U=str(u),V=str(v)))

rng=random.Random(105220261203)
perturbations=0; rational_roots=0; specialization_checks=0; division_checks=0
# Synthetic transfer points, NOT actual unitary-perfect numbers.
for X in range(1,201):
    Y=(5**X).bit_length()-1
    z=Q(5**X,2**Y); w=2/z
    a=Y+rng.randrange(0,30); e=X+rng.randrange(0,30)
    u=z/(1+Q(1,2**a)); v=w/(1+Q(1,5**e))
    assert 0<z-u<4*Q(1,5**X) and 0<w-v<2*Q(1,5**X)
    # Only test the [1,2]^2 perturbation estimate on its stated domain.
    if min(u,v)<1: continue
    for d in range(1,8):
        P={(i,j):rng.randrange(-10,11) for i in range(d+1) for j in range(d-i+1)}
        P={k:c for k,c in P.items() if c}
        if not P: continue
        H=max(map(abs,P.values())); M=2**d*(d+1)**2*H
        Qc=specialize(P,d)
        qz=sum((c*z**k for k,c in Qc.items()),Q(0))
        assert qz==z**d*peval(P,z,w)
        assert sum(map(abs,Qc.values()))<=M
        assert abs(z**d*(peval(P,z,w)-peval(P,u,v)))<=3*d*2**d*M*Q(1,5**X)
        perturbations+=1
        quo,rem=strip_hyperbola(P)
        assert reconstruction(quo,rem)==P
        assert (not Qc)==(not rem)
        division_checks+=1; specialization_checks+=1
    # A planted rational root of Q: numerator 5^X divides constant.
    P={(1,0):2**Y,(0,0):-5**X}
    Qc=specialize(P,1)
    assert sum(c*z**k for k,c in Qc.items())==0
    assert Qc[min(Qc)]%5**X==0
    rational_roots+=1

# Check elementary gap recurrence for representative fixed X,Y and small sets.
# These are tests, not the proof over all primes. Avoid enormous recurrence sizes.
primes=[3,7,11,13,17,19,23,29,31,37]
gap_checks=0
for X in range(1,5):
    Y=(5**X).bit_length()-1; R=Q(2**(Y+1),5**X)
    delta=R-1
    for k in range(0,min(Y,3)+1):
        if k:
            m=(2*R/delta).__ceil__()
            delta=min(delta/2,Q(1,5**X*m**k))
        for S in combinations(primes,k):
            f=abundance(S)
            if f<R:
                assert R-f>=delta
                gap_checks+=1
print(json.dumps(dict(status='EXACT_ARITHMETIC_CONTROLS_PASSED',actual_known_controls=controls,
                      polynomial_perturbations=perturbations, specialization_checks=specialization_checks,
                      division_checks=division_checks, rational_root_controls=rational_roots,
                      gap_checks=gap_checks,lean_kernel_verified=False,matveev_proved_by_script=False,
                      original_H2_proved=False),indent=2,ensure_ascii=False))
