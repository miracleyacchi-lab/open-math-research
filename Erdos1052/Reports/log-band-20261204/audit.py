#!/usr/bin/env python3
"""Exact controls of the logarithmic-band counting argument.
Synthetic data exercise the arithmetic; they are not H2 balances.
"""
from math import comb, prod, isqrt, gcd
from itertools import combinations
from random import Random
import json

A=2**44

def ell(x):
    assert x>=1
    return x.bit_length()

def choose(n,k): return comb(n,k) if n>=k else 0

def gt_shift(x,b,y,k):
    """Exact comparison x**b > y**b * 2**k, for x,y>0,k>=0."""
    lx,ly=ell(x),ell(y)
    if (lx-1)*b>=ly*b+k:return True
    if lx*b<=(ly-1)*b+k:return False
    # x is often just below a power of two. Bernoulli proves
    # x**b > 2**(lx*b-1) if b*(2**lx-x) < 2**(lx-1).
    # This removes almost all of the large-power comparisons.
    if b*((1<<lx)-x)<(1<<(lx-1)) and pow2_gt(lx*b-1-k,y,b):
        return True
    if not pow2_gt(lx*b-k,y,b):return False
    return x**b>(y**b<<k)

def pow2_gt(k,y,b):
    if k<0:return False
    if k>=ell(y)*b:return True
    if k<=(ell(y)-1)*b:return False
    return (1<<k)>y**b

def primes(n):
    b=bytearray(b'\1')*(n+1);b[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if b[p]:b[p*p:n+1:p]=b'\0'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if b[p]]

# The product form of the elementary Chebyshev inequality, verified
# without logs. The mathematical proof uses dyadic central binomials.
ps=primes(10000);P=1;k=0;cheb=0
for T in range(2,10001):
    if k<len(ps) and ps[k]==T:P*=T;k+=1
    assert P<2**(4*T)
    cheb+=1

# Exact small-order unions on actual primes (arithmetic controls only).
# All q in the selected group are >T, so a selected d has a small order
# iff it is contained in a divisor mask of 2^i-1 or 5^i-1.
rng=Random(1052);unions=[]
for D in (3,4,5,6,7,8):
    for _ in range(8):
        T=rng.randrange(5,min(100,2**(D+1))+1)
        pool=[q for q in ps if q not in (2,3,5) and 2**D<=q<2**(2*D) and q>T]
        if len(pool)<2:continue
        qs=sorted(rng.sample(pool,min(10,len(pool))))
        t=rng.randint(1,min(4,len(qs)));v=3*T//D
        marked=set();mask_count=0
        for beta in (2,5):
            for i in range(1,T):
                n=beta**i-1
                group=[q for q in qs if n%q==0]
                assert len(group)<=v
                marked.update(combinations(group,t));mask_count+=1
        assert len(marked)<=2*T*choose(v,t)
        unions.append(dict(D=D,T=T,t=t,qs=qs,total=choose(len(qs),t),small=len(marked),forced=choose(len(qs),t)-len(marked),mask_count=mask_count))

# Exact combinatorial argument. On r>=2 max(v,t), the number of
# excluded leaf-only subsets is <half the subsets when 2^t>4T.
# These checks vary t, v, and r, not a presumed finite H2 cutoff.
binom_controls=0
for t in range(1,65):
    for v in (0,1,t//2,t,2*t,4*t,10*t):
        for r in (2*max(t,v),2*max(t,v)+1,3*max(t,v)):
            assert choose(r,t)>=2**t
            assert choose(v,t)*2**t<=choose(r,t)
            for T in (1, max(1,(2**t-1)//4)):
                if 2**t>4*T:
                    assert 2*(choose(r,t)-2*T*choose(v,t))>choose(r,t)
                    assert choose(r,t)-2*T*choose(v,t)>2**(t-1)
                    binom_controls+=1

# Check all constants in the band estimate for varying n and K budgets.
# n is a bit length, not the huge integer N itself.
parameter_controls=0
for n in list(range(2,1025))+[2**j+k for j in (10,20,45,100,500) for k in (-1,0,1)]:
    m=ell(n)
    for c in (1,2,3,10,100):
        t=50+m+ell(c+1);U=A*(1+n);Tc=51+ell(c+1)
        assert 2**t>4*U and 2**(t-1)>c*n and t<=Tc*m
        for j in range(m):
            D=2**j
            if D>=n:continue
            T=A*(1+min(n,2*t*D));v=3*T//D
            assert T<=U and T<=3*A*t*D and max(t,v)<=9*A*t
            assert 4*T+2*D*(2*max(t,v)-1)<48*A*t*D
            assert 4*T//D+2*max(t,v)-1<30*A*t
            parameter_controls+=1

# Exact dyadic cap: p/b bounds log_2 y by n^(p/b), lambda/b is a
# possible lifting-valuation growth exponent, with p+lambda<b.
# mode='multiplicity': all exponent multiplicities <=H, lambda=0.
# mode='lifting': max u_q<=H*n^(lambda/b), n>=2^45 for the sharper
# all-divisor reduction. Below that point the cap includes everything.
def cap(c,H,p,b,mode,lam=0):
    assert 0<=p<b and 0<=lam and p+lam<b and c>=1 and H>=1
    Tc=51+ell(c+1)
    if mode=='multiplicity':
        assert lam==0
        C1=H;extra=0;jmin=1
    else:
        assert mode=='lifting'
        C1=2*H+8*c;extra=94+2*ell(c+3);jmin=45
    z=p+lam;B=2*(96*A*Tc*C1+extra)
    j0=max(jmin,(2*b+b-z-1)//(b-z))
    while not pow2_gt((b-z)*j0,B*(j0+1),b):j0+=1
    # The ratio 2^((1-z/b)j)/(j+1) increases for every j>=j0.
    for j in range(j0,j0+20):
        assert pow2_gt((b-z)*j,B*(j+1),b)
    last=jmin-1;excluded=0
    for j in range(jmin,j0):
        m=j+1;t=50+m+ell(c+1)
        off=0 if mode=='multiplicity' else 2*(45+ell(c+3)+2*m)
        v=2**j-1-off
        # C1*n^((p+lambda)/b) is an upper bound for
        # (2u_max+8c) log_2 y in the lifting case.
        if v>0 and gt_shift(v,b,96*A*t*C1,z*m):excluded+=1
        else:last=j
    return dict(c=c,H=H,p=p,b=b,lam=lam,mode=mode,jmin=jmin,B=B,j0=j0,refined=last+1,excluded_intervals=excluded,interval_count=j0-jmin)

caps=[]
for c in (1,2,5,10):
    for H in (1,2,10):
        for p,b in ((1,2),(3,4),(9,10),(99,100)):
            caps.append(cap(c,H,p,b,'multiplicity'))
            caps.append(cap(c,H,p,b,'lifting'))
# Growing u_q example: theta=1/2, lambda=1/4 (sum=3/4), and others.
for c in (1,2,5):
    for H in (1,10):
        for p,b,lam in ((2,4,1),(1,10,8),(2,10,3)):
            caps.append(cap(c,H,p,b,'lifting',lam))

# Factorial bound used in the all-divisor combination: 6^R R!>=R^R.
F=1
for r in range(1,1001):
    F*=6*r
    assert F>=r**r

out=dict(chebyshev_controls=cheb,order_union_cases=unions,union_subset_controls=sum(z['total'] for z in unions),low_order_subsets=sum(z['small'] for z in unions),binomial_controls=binom_controls,band_parameter_controls=parameter_controls,factorial_controls=1000,caps=caps,cap_intervals=sum(z['interval_count'] for z in caps),cap_endpoint_controls=20*len(caps))
print(json.dumps(out,sort_keys=True,indent=2))
