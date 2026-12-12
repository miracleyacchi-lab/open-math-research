"""Exact all-size core and root-order sieve, 2026-12-12.
Run default or --independent. No finite search substituted for universal tail proof.
"""
from fractions import Fraction as F
from math import isqrt,prod
from collections import defaultdict
from functools import lru_cache
import sys,json
B=2**20
RES={3,5,79,157,313}
OLD=(3,5,7,11497,18013,11071)
C15={7,13,19,31,37,61,73,103,127,199,397,487,499,997,1279}
C21=C15|{823,1249,1459,1993,2539,2557}
COMMON={7,19,31,127,199,499,1249,1279}
NINTH=(1999,4999,5119,8191)
S11=[COMMON|{q} for q in NINTH]
NEW=(463,503,883,1531,2383,3947,4111,4391,18229,33029)
ind='--independent' in sys.argv
if ind:
    sieve=bytearray(b'\x01')*(B+2);sieve[:2]=b'\x00\x00'
    for p in range(2,isqrt(B+1)+1):
        if sieve[p]:sieve[p*p::p]=b'\x00'*((B+1-p*p)//p+1)
    primes=[p for p in range(2,isqrt(B+1)+1) if sieve[p]]
    def isprime(p):return bool(sieve[p])
    def fac(n):
        r=[]
        for q in primes:
            if q*q>n:break
            if n%q:continue
            w=0
            while n%q==0:n//=q;w+=1
            r.append((q,w))
        if n>1:r.append((n,1))
        return r
else:
    spf=list(range(B+2))
    for p in range(2,isqrt(B+1)+1):
        if spf[p]==p:
            for q in range(p*p,B+2,p):
                if spf[q]==q:spf[q]=p
    def isprime(p):return p>1 and spf[p]==p
    def fac(n):
        r=[]
        while n>1:
            q=spf[n];w=0
            while n%q==0:n//=q;w+=1
            r.append((q,w))
        return r

def trees():
    E={};V={};M={};L=[];links=defaultdict(list)
    for p in range(7,B+1,6):
        if p in RES or not isprime(p):continue
        f=fac(p+1);ch=[q for q,w in f if q not in (2,5)]
        if any(q not in (2,5) and (w!=1 or q not in E) for q,w in f):continue
        vs={p};mask=0
        for q in ch:
            if (vs&V[q]) if ind else (mask&M[q]):break
            vs.update(V[q]);mask|=M[q]
        else:
            if not ch:mask=1<<len(L);L.append(p)
            else:links[min(ch)].append(p)
            E[p]=ch;V[p]=frozenset(vs);M[p]=mask
    return E,V,L,links
E,V,L,links=trees()
assert len(E)==1392 and len(L)==23
U=lambda p:F(p+1,p-1)
BASE=lambda k:F(4,3)*F(320,313)*F(2**(k+1)+2,2**(k+1)+1)*(1+F(1,2**40))**2
T=F(0);w=0
while 5**w<=B+1:
    h=1
    while 2**h*5**w<=B+1:h+=1
    T+=F(8,2**h*5**w);w+=1
T+=F(5,5**w)
assert T==F(4919017,102400000000)

def caps(forbid=None):
    def first(p):
        if ind:
            q=2*p-1
            while q<=B:q+=6*p
        else:
            m=2+6*max(0,((B+1)//p-2)//6+1);q=m*p-1
        assert q>B
        return U(q)
    if ind:
        @lru_cache(None)
        def val(p):
            return F(p+1,p)*max([first(p)]+[val(q) for q in links[p] if forbid not in V[q]])
        return {p:val(p) for p in L if forbid not in V[p]}
    c={}
    for p in reversed(E):
        if forbid in V[p]:continue
        c[p]=F(p+1,p)*max([first(p)]+[c[q] for q in links[p] if q in c])
    return {p:c[p] for p in L if p in c}

def allcap(k,p):return BASE(k)*prod(caps(p).values())/(1-T)
def ceil12(x):
    n=(x.numerator*10**12+x.denominator-1)//x.denominator
    return f'{n//10**12}.{n%10**12:012d}'
# All-size C15 certified at k>=15 (not just literal high-dyadic k>=20).
bounds15={p:allcap(15,p) for p in sorted(C15)}
assert all(x<2 for x in bounds15.values())
# Re-certify prior four signatures before using them (k>=20).
c=caps();ranked=sorted(c,key=lambda p:(c[p],-p),reverse=True)
assert set(ranked[:8])==COMMON
v=BASE(20)*prod(c[p] for p in ranked[:8]);assert v/(1-T)<2
for p in COMMON:
    assert BASE(20)*prod(c[q] for q in [x for x in ranked if x!=p][:9])<2
assert v*U(B+1)<2
assert sorted(p for p in ranked[8:] if v*c[p]>=2)==list(NINTH)
# L=11 exact 9 residual leaves, no high leaves. Omitting p may remove a signature.
bounds21={}
for p in sorted(C21-C15):
    c=caps(p)
    z=max([BASE(20)*prod(c[q] for q in s) for s in S11 if s<=c.keys()] or [F(0)])
    assert z<2;bounds21[p]=z

def locks(C):
    assert all(V[p]<=C for p in C)
    D={}
    for p in C:
        for q in E[p]:
            assert q not in D or D[q]==p;D[q]=p
    return D
D=locks(C15);D21=locks(C21)
assert D=={7:13,13:103,19:37,31:61,37:73,61:487,199:397,499:997}

def valid(D):
    R=set()
    for p,ch in E.items():
        if all(q in R and D.get(q,p)==p for q in ch):R.add(p)
    return R
A=valid(D);A21=valid(D21)
assert len(A)==185

def order5(p):
    n=p-1
    for q,_ in fac(n):
        while n%q==0 and pow(5,n//q,p)==1:n//=q
    assert pow(5,n,p)==1 and all(pow(5,n//q,p)!=1 for q,_ in fac(n))
    return n

# Baseline: exclude intrinsic forest conflicts before new forced parent constraints.
# C15: additionally enforce locks (including true-root restriction).
base={};full={};extra={};roots=[];roots21=[];cnt=0
for p in range(17,B+1,8):
    if p==313 or not isprime(p):continue
    o=order5(p)
    if o%16!=8:continue
    d=o//8
    if any(d%q==0 for q in OLD):continue
    cnt+=1
    if p not in E:base.setdefault(d,p)
    if p not in A or p in D:full.setdefault(d,p)
    else:roots.append((d,p))
    if p not in A21 or p in D21:extra.setdefault(d,p)
    else:roots21.append((d,p))

def minimal(C):
    # Independent direct divisor test, using all proper divisor indices present.
    if ind:
        def divs(n):
            d=[1]
            for p,w in fac(n):d=[x*p**j for x in d for j in range(w+1)]
            return d
        return [(d,p) for d,p in sorted(C.items()) if not any(x!=d and x in C for x in divs(d))]
    R=[]
    for d,p in sorted(C.items()):
        if not any(d%q==0 for q,_ in R):R.append((d,p))
    return R
M0=minimal(base);M=minimal(full);M21=minimal(extra)
new=[(d,p) for d,p in M if not any(d%q==0 for q,_ in M0)]
assert len(base)==3119 and len(full)==3136 and len(M0)==1737 and len(M)==1738
assert tuple(d for d,p in new)==NEW and all(isprime(d) for d,p in new)
assert roots==[(38933,934393)] and roots21==[]
assert 38933 in extra and not any(38933%d==0 for d,p in M)
print(json.dumps(dict(cutoff=B,trees=len(E),leaves=len(L),C15=sorted(C15),C15_bounds_k15={p:ceil12(x) for p,x in bounds15.items()},
    C21=sorted(C21),additional_L11_omission_caps={p:ceil12(x) for p,x in bounds21.items()},
    locks=sorted(D.items()),locks_L11=sorted(D21.items()),compatible_trees=len(A),compatible_trees_L11=len(A21),
    screened_order_roots=cnt,baseline_bad=len(base),full_bad=len(full),baseline_minimal=len(M0),minimal=len(M),
    minimal_prime_count=sum(isprime(d) for d,p in M),new_prime_obstructions=new,
    eligible_small_nonbase_roots=roots,eligible_small_nonbase_roots_L11=roots21,
    minimum_case_38933_witness=extra[38933],minimal_certificates=M),sort_keys=True))
