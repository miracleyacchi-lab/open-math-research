#!/usr/bin/env python3
"""Standalone exact arithmetic reproduction of the odd-e root-gap controls."""
from math import isqrt,gcd,prod
import json
B=500000
sieve=bytearray(b'\1')*(B+1);sieve[0:2]=b'\0\0'
for p in range(2,isqrt(B)+1):
    if sieve[p]:sieve[p*p:B+1:p]=b'\0'*((B-p*p)//p+1)
small=[p for p in range(2,isqrt(B+1)+2) if sieve[p]]
def fac(n):
    out=[]
    for p in small:
        if p*p>n:break
        while n%p==0:out.append(p);n//=p
    if n>1:out.append(n)
    return out
def vp(n,q):
    k=0
    while n%q==0:n//=q;k+=1
    return k
# Enumerate exact order by all divisors of p-1. Filter by the two-part of
# order without using the primary order reduction algorithm.
qr=mixed=high=par=0;groups={}
for p in range(7,B+1,2):
    if not sieve[p]:continue
    n=p-1;s=vp(n,2);t=n//2**s
    if pow(5,t,p)!=p-1:continue # exact two-part 2
    ds={1}
    for q in fac(t):ds|={q*d for d in ds}
    d=next(d for d in sorted(ds) if pow(5,d,p)==p-1)
    if d<=1 or gcd(d,15)!=1:continue
    h=vp(p+1,2);w=vp(p+1,5);J=(p+1)//(2**h*5**w)
    assert (p-1)%(2*d)==0 and pow(5,d,p)==p-1
    qr+=1
    # Euler criterion direct, independent of abstract reciprocity argument.
    if w:
        assert p%4==1 and pow(5,(p-1)//2,p)==1;mixed+=1
    if h>=2:
        assert not w and pow(5,(p-1)//2,p)==p-1;high+=1
    if p%3==1 and (h+w)%2 and gcd(J,30)==1:par+=1
    groups.setdefault(d,[]).append([p,h,w,J])
assert [qr,mixed,high,par]==[7759,1081,6479,525]
# Recursive factorization of the entire source, not a Mobius product.
C={};normal=0;ppv=0;complete=[]
for d in range(1,502,2):
    divs=[j for j in range(1,d,2) if d%j==0]
    x=prod(C[j] for j in divs)
    assert (5**d+1)%x==0
    C[d]=(5**d+1)//x
    if d<=1 or gcd(d,15)!=1:continue
    ps=set(fac(d));R=prod(ps);k=d//R;eps=(-1)**len(ps)
    phi=sum(gcd(j,d)==1 for j in range(1,d+1))
    assert vp(C[d]-1,5)==k and ((C[d]-1)//5**k)%5==eps%5
    assert 19*5**phi<=24*C[d] and 19*C[d]<=24*5**phi
    normal+=1
    if len(ps)==1:
        assert vp(C[d]-1,2)==1+vp(next(iter(ps))-1,2);ppv+=1
    rr=groups.get(d,[])
    if prod(r[0] for r in rr)!=C[d]:continue
    H=sum(r[1] for r in rr);W=sum(r[2] for r in rr);J=prod(r[3] for r in rr);delta=phi-W;s=len(rr)
    z=5**delta-2**(H-s)*J
    assert delta>=1 and z>0 and z%d==0
    assert 48*5**delta>19*2**H*J and 19*5**delta<24*2**H*J
    complete.append([d,rr,delta,z])
assert normal==133 and ppv==98
assert [x[0] for x in complete]==[7,11,13,19]
# Enumerate residues by testing every odd J, rather than modular inversion.
pairs=0;seq=0
for d in range(3,602,2):
    if gcd(d,15)!=1:continue
    hs=[]
    for h in range(3,164,2):
        b=pow(2,h-1,d)
        for J in range(1,d+1,2):
            if b*J%d==1:hs.append((h,J))
    for i,(h1,J1) in enumerate(hs):
        for h2,J2 in hs[i+1:]:
            # Subtract the two original exact-order divisibilities.
            assert ((2**(h2-h1)*J2-J1)%d)==0
            assert 2**(h2-h1)*J2>=d+J1
            pairs+=1
    for k in (2,4,6,8,12,20,41):
        if len(hs)<k:continue
        r=hs[:k];prodJ=prod(J for h,J in r)
        assert prod(2**(h-1)*J for h,J in r)>d**k
        assert 2**(r[-1][0]-r[0][0])*prod(J for h,J in r[1:])>= (d+1)**(k-1)
        seq+=1
assert pairs==126775 and seq==1043
# Prime-power large-child inequality: solve for the integer multiplier l
# instead of finding J by modular inversion; test the exact least J.
pp=0;leaf=0
for q in range(7,1001):
    if not sieve[q]:continue
    t=vp(q-1,2)
    for j in range(1,6):
        d=q**j
        for h in range(3,t+2,2):
            c=2**(h-1)
            assert d%c==1
            l=c-1;J=(l*d+1)//c
            assert (l*d+1)%c==0 and 1<=J<=d and 4*J>=3*d+1
            pp+=1
    k=q-1
    for p in set(fac(k)):
        while k%p==0 and pow(5,k//p,q)==1:k//=p
    if vp(k,2)>=t-1:
        for w in range(1,9):
            z=(k if k%2==0 else 2*k)*w
            assert (pow(5,z,2**(t+1))-1)%2**(t+1)==0
            leaf+=1
assert pp==530 and leaf==1184
print(json.dumps(dict(prime_controls=[qr,mixed,high,par],cyclotomic_controls=normal,prime_power_valuation_controls=ppv,complete_factorizations=len(complete),synthetic_gap_pairs=pairs,sequence_controls=seq,prime_power_child_controls=pp,mixed_leaf_controls=leaf,all_expected_counts_match=True),sort_keys=True,indent=2))
