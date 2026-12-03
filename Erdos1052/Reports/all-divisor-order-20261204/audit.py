#!/usr/bin/env python3
"""Exact arithmetic controls of the all-divisor order argument.
No finite control is a proof of Matveev's theorem or a sample H2 solution.
"""
from math import gcd, prod, isqrt
from itertools import product
from random import Random
from fractions import Fraction as F
import json


def fac(n):
    ans={}; p=2
    while p*p<=n:
        while n%p==0:
            ans[p]=ans.get(p,0)+1;n//=p
        p=3 if p==2 else p+2
    if n>1:ans[n]=ans.get(n,0)+1
    return ans

def vp(n,p):
    assert n>0
    k=0
    while n%p==0:k+=1;n//=p
    return k

def u(q):return max(vp(2**(q-1)-1,q),vp(5**(q-1)-1,q))
def order(a,d,phi):
    r=phi
    for q in fac(phi):
        while r%q==0 and pow(a,r//q,d)==1:r//=q
    assert pow(a,r,d)==1
    return r

def ceil_log(n,b):
    k=0;t=1
    while t<n:k+=1;t*=b
    return k

# Exact integer cyclotomic recursion, including the base factor 6.
C={1:6};packets=0;composites=0;order_controls=0;max_ratio=F(0)
for d in range(7,2002,2):
    if gcd(d,15)!=1:continue
    f=fac(d); divs=[prod(q**j for q,j in zip(f,js)) for js in product(*(range(m+1) for m in f.values()))]
    Q=5**d+1;D=prod(C[x] for x in divs if x<d)
    assert Q%D==0;Q//=D;C[d]=Q
    phi=prod(q**(m-1)*(q-1) for q,m in f.items());k=d//prod(f)
    assert Q>1 and gcd(Q,10)==1
    rho=F(Q,5**phi)
    assert 0<rho<2 and rho!=1
    assert abs(rho-1)*5**k<F(5,2)
    max_ratio=max(max_ratio,abs(rho-1)*5**k)
    T=prod(q**max(0,m-u(q)) for q,m in f.items())
    assert k%T==0
    for beta in (2,5):
        assert order(beta,d,phi)%T==0;order_controls+=1
    packets+=1;composites+=len(f)>1

# The divisor multiplicity identity, checked against full explicit enumeration.
rng=Random(1052);alloc=0;excess=0;synthetic=0;nonzero=0
for t in range(700):
    qs=rng.sample([7,13,19,31,37,43,61,67],rng.randrange(1,5))
    ms=[rng.randrange(1,8) for _ in qs]
    us=[u(q) for q in qs] if t%2==0 else [rng.randrange(1,5) for q in qs]
    tau=prod(m+1 for m in ms);Tsum=[0]*len(qs)
    for js in product(*(range(m+1) for m in ms)):
        for i,j in enumerate(js):Tsum[i]+=max(0,j-us[i])
    targets=[tau//(m+1)*max(0,m-v)*(max(0,m-v)+1)//2 for m,v in zip(ms,us)]
    assert Tsum==targets
    # Per-coordinate exact inequalities used in the aggregate log bounds.
    for m,v in zip(ms,us):
        t0=max(0,m-v)
        assert t0*(t0+1)>=(m-2*v)*(m+1)
        assert F(t0*t0,m+1)<=F(t0*(t0+1),m+1)
        if v==1:assert 3*t0*(t0+1)>=2*(m-1)*(m+1)
        excess+=1
    alloc+=1

# Larger synthetic packet allocations with genuine lifting valuations;
# count the number of extra roots required by the exact integer inequality.
# Use a deliberately small L (or U in alternate controls) so the tests
# include positive deficits. These are not claimed to be feasible forests.
for t in range(240):
    qs=rng.sample([7,13,19,31,37,43],1+t%2)
    ms=[rng.randrange(30,65) for _ in qs];us=[u(q) for q in qs]
    tau=prod(m+1 for m in ms);e=prod(q**m for q,m in zip(qs,ms))
    L=12;U=2**44*(1+e.bit_length()) if t%2==0 else 5
    R=0;clip_prod=1;clip_n=0;all_prod=1
    for js in product(*(range(m+1) for m in ms)):
        if not any(js):continue
        T=prod(q**max(0,j-v) for q,j,v in zip(qs,js,us))
        z=L*U;r=0
        while z<=T:r+=1;z*=U
        assert T<L*U**(r+1)
        if T>=L*U:
            assert r>0 and T<L*U*U**r
            # Check clipped product for a sparse sample to avoid enormous ints.
            if synthetic%67==0:clip_prod*=T;clip_n+=1
            nonzero+=1
        R+=r
        synthetic+=1
    assert R>=0
    assert clip_prod<=(L*U)**clip_n*U**R

# Explicit finite-alphabet bitlength cap under M5<=e^c.
def bitcap(S,c):
    W=sum(q.bit_length() for q in S);V=sum(u(q)*q.bit_length() for q in S)
    A=1+2*V+2*(c+3).bit_length()+90*(1+c*W); B=4+2*c*W
    k=1
    while 2**k<=A+B*(k+1):k+=1
    return dict(S=S,c=c,W=W,V=V,A=A,B=B,k=k,N=2**k)
examples=[];endpoint=0
for S in ([13],[43],[13,19],[13,19,31],[13,19,31,37,43]):
    for c in (1,2,3,5,10):
        z=bitcap(S,c);examples.append(z)
        A,B,k,N=z['A'],z['B'],z['k'],z['N']
        assert N>A+B*(k+1) and N>B
        for j in range(k,k+20):
            assert 2**j>A+B*(j+1);endpoint+=1

# Exact sample of prior polynomial-bound dyadic estimate.
for n in range(16,4097):
    # log2(n)<=sqrt(n) is tested only at perfect squares for integer precision;
    # the proof uses monotonicity for real x>=16.
    if isqrt(n)**2==n:assert n<=2**isqrt(n)

# Compute the integer square-root cap for a fixed exponent prime.
local_caps=[]
for q in (13,19,43,67):
    for power in (12,100,1000,10000):
        K=10**power;R=0;P=1;v=u(q)
        while P*(6*(R+1)+1)<=K:R+=1;P*=6*R+1
        L=3+K.bit_length();coarse=R+2*v-1
        U=2**44*(1+coarse*q.bit_length())
        b=ceil_log(U,q);h=v+ceil_log(L*U,q)
        cap=min(coarse,h+isqrt(2*b*R))
        assert P<=K<P*(6*(R+1)+1)
        assert q**b>=U and q**(h-v)>=L*U
        # If m>cap, either the old budget fails or the triangular sum does.
        m=cap+1
        assert m>coarse or ((m-h)*(m-h+1))>2*b*R
        local_caps.append(dict(q=q,power=power,u=v,R=R,b=b,h=h,coarse=coarse,cap=cap))

print(json.dumps(dict(cyclotomic_packets=packets,composite_packets=composites,
    order_controls=order_controls,normalizer_max_ratio=str(max_ratio),
    allocation_controls=alloc,excess_controls=excess,
    synthetic_packet_controls=synthetic,positive_deficit_controls=nonzero,
    bitcap_endpoint_controls=endpoint,examples=examples,local_caps=local_caps),sort_keys=True,indent=2))
