#!/usr/bin/env python3
"""Independent exact controls for the all-divisor order and counting lemmas."""
from fractions import Fraction as F
from itertools import product
from math import prod,gcd,isqrt
from random import Random
import json

def factors(n):
    out=[]
    for q in range(2,isqrt(n)+1):
        if n%q:continue
        j=0
        while n%q==0:n//=q;j+=1
        out.append((q,j))
    if n>1:out.append((n,1))
    return out

def valuation(n,p):
    j=0
    while n%p==0:n//=p;j+=1
    return j

def vq_unit(q):
    # compute the lifting exponent with modular powers, not integer factorization
    h=1
    while any(pow(b,q-1,q**(h+1))==1 for b in (2,5)):h+=1
    return h

a=json.load(open('audit.json'));packets=composite=orders=0;maximum=F(0)
for d in range(7,2002,2):
    if gcd(d,15)!=1:continue
    f=factors(d); phi=prod(q**(m-1)*(q-1) for q,m in f)
    Q=F(1)
    for mask in product((0,1),repeat=len(f)):
        j=d//prod(q for (q,m),b in zip(f,mask) if b)
        Q*=F(5**j+1)**((-1)**sum(mask))
    assert Q.denominator==1 and gcd(Q.numerator,10)==1 and Q>1
    k=d//prod(q for q,m in f);rho=Q/5**phi
    assert 0<rho<2 and rho!=1 and abs(rho-1)*5**k<F(5,2)
    maximum=max(maximum,abs(rho-1)*5**k)
    T=prod(q**max(0,m-vq_unit(q)) for q,m in f)
    assert k%T==0
    for b in (2,5):
        x=b%d;h=1
        while x!=1:
            x=x*b%d;h+=1
            assert h<=phi
        assert h%T==0;orders+=1
    packets+=1;composite+=len(f)>1
assert (packets,composite,orders)==tuple(a[k] for k in ('cyclotomic_packets','composite_packets','order_controls'))
assert str(maximum)==a['normalizer_max_ratio']

# Independent divisor count via recurrence: append one prime-power family
# and track how often each exponent occurs. Use the same seeded allocation
# inputs as audit.py, but not its explicit divisor Cartesian product.
rng=Random(1052);allocation=excess=0
for t in range(700):
    qs=rng.sample([7,13,19,31,37,43,61,67],rng.randrange(1,5))
    ms=[rng.randrange(1,8) for _ in qs]
    us=[vq_unit(q) for q in qs] if t%2==0 else [rng.randrange(1,5) for q in qs]
    acc=[];n=1
    for m,v in zip(ms,us):
        acc=[x*(m+1) for x in acc]+[n*sum(max(0,j-v) for j in range(m+1))]
        n*=m+1
        excess+=1
    for i,(m,v) in enumerate(zip(ms,us)):
        z=max(0,m-v)
        assert 2*acc[i]*(m+1)==n*z*(z+1)
        assert 2*acc[i]>=n*(m-2*v)
        if v==1:assert 6*acc[i]>=2*n*(m-1)
    allocation+=1
assert allocation==a['allocation_controls'] and excess==a['excess_controls']

# Independently compute minimal required internal counts by binary search
# for the exponent of U (rather than repeated multiplication).
def min_r(T,L,U):
    if T<L*U:return 0
    lo=0;hi=T.bit_length()+1
    assert T<L*U**(hi+1)
    while hi-lo>1:
        mid=(hi+lo)//2
        if T<L*U**(mid+1):hi=mid
        else:lo=mid
    assert T<L*U**(hi+1) and T>=L*U**hi
    return hi
count=positive=0
for t in range(240):
    qs=rng.sample([7,13,19,31,37,43],1+t%2)
    ms=[rng.randrange(30,65) for _ in qs];us=[vq_unit(q) for q in qs]
    e=prod(q**m for q,m in zip(qs,ms));L=12;U=2**44*(1+e.bit_length()) if t%2==0 else 5
    R=0
    # Independent generation of the multiset of T-values, including repeats.
    vals=[1]
    for q,m,v in zip(qs,ms,us):
        vals=[x*q**max(0,j-v) for x in vals for j in range(m+1)]
    vals.remove(1) # the d=1 packet only; all other equal values retained
    for T in vals:
        r=min_r(T,L,U);R+=r;positive+=r>0;count+=1
assert count==a['synthetic_packet_controls'] and positive==a['positive_deficit_controls']

# Check the bitlength endpoint by independent enumeration of powers of 2.
def bit(n):
    r=0
    while n:n//=2;r+=1
    return r
ends=0
for z in a['examples']:
    S,c=z['S'],z['c'];W=sum(bit(q) for q in S);V=sum(vq_unit(q)*bit(q) for q in S)
    A=1+2*V+2*bit(c+3)+90*(1+c*W);B=4+2*c*W
    n=2;k=1
    while n<=A+B*(k+1):n*=2;k+=1
    assert (A,B,k,n,W,V)==tuple(z[k] for k in ('A','B','k','N','W','V'))
    for i in range(20):assert n*2**i>A+B*(k+i+1);ends+=1
assert ends==a['bitcap_endpoint_controls']
# Verify the fixed-prime bound using independent factorial products and
# binary search for the integer logarithms.
def cl(n,q):
    lo=-1;hi=n.bit_length()
    while hi-lo>1:
        m=(hi+lo)//2
        if q**m>=n:hi=m
        else:lo=m
    return hi
local=0
for z in a['local_caps']:
    q,K=z['q'],10**z['power'];v=vq_unit(q);R=z['R']
    P=prod(6*i+1 for i in range(1,R+1))
    assert P<=K<P*(6*R+7)
    coarse=R+2*v-1;U=2**44*(1+coarse*bit(q));L=3+bit(K)
    b=cl(U,q);h=v+cl(L*U,q);cap=min(coarse,h+isqrt(2*b*R))
    assert (v,coarse,b,h,cap)==tuple(z[key] for key in ('u','coarse','b','h','cap'))
    local+=1

print(json.dumps(dict(cyclotomic_packets=packets,composite_packets=composite,
    order_controls=orders,allocation_controls=allocation,excess_controls=excess,
    synthetic_packet_controls=count,positive_deficit_controls=positive,
    bitcap_endpoint_controls=ends,local_cap_controls=local,all_shared_counts_match=True),sort_keys=True,indent=2))
