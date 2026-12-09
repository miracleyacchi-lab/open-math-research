"""Finite exact regression, not a proof by search or a new H2 solver."""
from fractions import Fraction as F
from itertools import combinations
from math import prod, isqrt
from collections import Counter
import json

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))

def fac(n):
    out = Counter()
    d=2
    while d*d<=n:
        while n%d==0:
            out[d]+=1;n//=d
        d+=1
    if n>1:out[n]+=1
    return out

def order(b,p):
    o=p-1
    assert prime(p) and b%p
    for q in fac(o):
        while o%q==0 and pow(b,o//q,p)==1:o//=q
    assert pow(b,o,p)==1
    return o

def v2(n):return (n&-n).bit_length()-1

counts=Counter()
# Direct Mersenne root selection; primality proved by trial division here.
ms=[(h,2**h-1) for h in range(2,32) if prime(2**h-1)]
for e in range(1,402,2):
    g=prod(q**k for q,k in fac(e).items() if order(2,q)%4)
    ps=[]
    for h,p in ms:
        counts['mersenne_modular_tests']+=1
        if pow(5,e,p)!=p-1:continue
        counts['mersenne_selected']+=1
        if p!=3:assert h%4==3
        d=order(5,p)//2
        assert e%d==0 and g%d==0
        ps.append(p)
    assert ((5**g+1)//2)%prod(ps)==0
    counts['aggregate_divisibilities']+=1
    if g<e:counts['strict_good_part']+=1;assert 3*g<=e
# Exact valuation checks; separate arithmetic from primality.
for w in range(2,1002,2):
    assert v2(2*(5**w-1))==3+v2(w)
    counts['lte_checks']+=1
for w in range(1,9):
    p=2*5**w-1
    if not prime(p):continue
    assert w%2==0
    assert v2(order(2,p))<=2
    counts['binary_prime_leaf_checks']+=1
# Reciprocal arithmetic and path telescoping.
for q in (3,5,7,11,31,101):
    for m in range(2,402,2):
        p=m*q-1
        assert F(2,p-1)<=F(4,m*q)
        counts['path_start_inequalities']+=1
        for k in (1,2,4,8):
            path=[2**j*(p-1)+1 for j in range(k)]
            assert prod(F(x+1,x) for x in path)<=F(p+1,p-1)
            counts['telescoping_checks']+=1
# Exact CRT counts and even truncation. Direct scan independently counts
# the simultaneous residue events; the count of a single event via
# residues modulo d is computed by integer division, not the scan.
for D in (64,128,256,512):
    for m in range(2,42,2):
        small=(2,3,5,7,11)
        full=sum(all(q*(m*q-1)%p for p in small) for q in range(D,2*D))
        pp=sum(prime(q) and prime(m*q-1) for q in range(D,2*D))
        assert pp<=full
        for r in (0,2,4):
            B=0;main=F(0);err=0
            for j in range(r+1):
                for s in combinations(small,j):
                    d=prod(s);nu=prod(1 if m%p==0 else 2 for p in s)
                    residues=[x for x in range(d) if x*(m*x-1)%d==0]
                    assert len(residues)==nu
                    n=sum((2*D-1-x)//d-(D-1-x)//d for x in residues)
                    scan=sum(q*(m*q-1)%d==0 for q in range(D,2*D))
                    assert n==scan and abs(F(n)-F(D*nu,d))<=nu
                    B+=(-1)**j*n;main+=(-1)**j*F(D*nu,d);err+=nu
                    counts['crt_events']+=1
            assert B>=full and abs(B-main)<=err
            counts['bonferroni_checks']+=1
        density=prod(F(p-(1 if m%p==0 else 2),p) for p in small)
        K=prod(F(p-1,p-2) for p in fac(m) if p>=3)
        assert density<=2*K*prod(F(p-1,p)**2 for p in small)
        counts['density_checks']+=1
# Independent weighted-factor expansion (exact fractions).
for m in range(1,2049):
    ps=[q for q in fac(m) if q>=3]
    K=prod(F(p-1,p-2) for p in ps)
    assert K==sum(prod(F(1,p-2) for p in s) for j in range(len(ps)+1) for s in combinations(ps,j))
    counts['singular_weight_expansions']+=1
# Finite Euler-product convergence check via telescoping.
for M in (3,10,100,1000):
    assert sum(F(1,n*(n-2)) for n in range(3,M+1))==F(3,4)-F(1,2*(M-1))-F(1,2*M)
    counts['telescoping_weight_checks']+=1
print(json.dumps(dict(status='PASS',counts=dict(sorted(counts.items())),scope='finite exact regressions; not H2 witnesses or asymptotic proof'),indent=2))
