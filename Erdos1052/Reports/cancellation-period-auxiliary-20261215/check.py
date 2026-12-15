"""Exact finite arithmetic for cancellation-period lemma; no H2 enumeration."""
from itertools import product
from math import isqrt, lcm, prod, gcd
import hashlib
import sys
import sympy as sp
sys.set_int_max_str_digits(0)
print("SymPy", sp.__version__)
# Two-copy mod-5 transition graph: 0 and output 4 forbidden.
checks = 0
for n in range(1, 13):
    for word in product((1,3), repeat=n):
        if len(set(word)) == 1:
            continue
        hits = []
        for q in range(1,5):
            x = q
            for h in word*2:
                x = (pow(2,h,5)*x-1)%5
                if x in (0,4):
                    break
            else:
                hits.append(q)
            checks += 1
        expect = [1] if word==(1,3) else [4] if word==(3,1) else []
        assert hits==expect, (word,hits)
print("mixed two-copy mod-5 controls:",checks)
# Cyclic orbit contains canonical run at G-2; first-return doubling
# h=1 iff the current residue exceeds G/2.
checks=0
for G in range(9,2000,2):
    P = int(sp.n_order(2,G))
    d = G-2
    r = G.bit_length()-2
    for j in range(r):
        assert d>G/2
        d=2*d-G
    assert 0<d<G/2
    assert r<P
    checks+=1
print("canonical orbit controls:",checks)
# Primitive-root prime sieve; independent SPF and SymPy paths.
limits = (31,630,1000000)
N = limits[-1]
spf = list(range(N+1))
for p in range(2,isqrt(N)+1):
    if spf[p]==p:
        for j in range(p*p,N+1,p):
            if spf[j]==j:
                spf[j]=p
def factors(n):
    fs={}
    while n>1:
        p=spf[n]
        fs[p]=fs.get(p,0)+1
        n//=p
    return fs
def extend(maxfs,fs):
    for p,e in fs.items():
        maxfs[p]=max(maxfs.get(p,0),e)
def build(fs):
    return prod(p**e for p,e in fs.items())
assert all(pow(2,(p-1)//q,p)!=1 for p in (11,13) for q in factors(p-1))
# For primitive roots, 2(p-1) steps hit zero at least twice
# unless the starting label is 1; verify small residue controls.
checks=0
for p in range(3,200):
    if spf[p]==p and all(pow(2,(p-1)//q,p)!=1 for q in factors(p-1)):
        for x in range(p):
            if x!=1:
                assert sum((1+pow(2,j,p)*(x-1))%p==0 for j in range(2*(p-1)))==2
            checks+=1
print("unit-run residue controls:",checks)
fs={2:2,3:1,5:1}
count=0; last=0; stages={}
for p in range(3,N+1,2):
    if spf[p]==p:
        f=factors(p-1)
        if all(pow(2,(p-1)//q,p)!=1 for q in f):
            extend(fs,f); count+=1; last=p
    if p in (31,629,999999):
        bound=p if p==31 else p+1
        stages[bound]=(build(fs),count,last,fs.copy())
fs2={2:2,3:1,5:1}
count2=0; last2=0; prev=2
for N0 in limits:
    for p in sp.primerange(prev+1,N0+1):
        f=sp.factorint(p-1)
        if p>2 and all(pow(2,(p-1)//q,p)!=1 for q in f):
            extend(fs2,f); count2+=1; last2=p
    prev=N0
    B,count,last,fs=stages[N0]
    assert (B,count,last,fs)==(build(fs2),count2,last2,fs2)
    print("N=",N0,"primitive primes=",count,"last=",last,
          "B=",B if N0==31 else "(omitted)",
          "digits=",len(str(B)),"bits=",B.bit_length(),
          "sha256(decimal B)=",hashlib.sha256(str(B).encode()).hexdigest())
assert 120 >= 4*(31-1)
assert 2*stages[31][0] >= 4*(630-1)
assert 2*stages[630][0] >= 4*(1000000-1)
print("bootstrap thresholds PASS; independent full sieve agrees")
