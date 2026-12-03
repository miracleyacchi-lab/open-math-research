#!/usr/bin/env python3
"""Independent exact controls; never imports the primary audit."""
import json
from math import prod,isqrt
from fractions import Fraction
from functools import lru_cache
from collections import deque,Counter

F=Fraction
# All source labels in the actual small controls are <=5^16+1 or 2^36+1.
L=isqrt(max(5**16+1,2**36+1))+1
sieve=bytearray(b'\x01')*(L+1);sieve[:2]=b'\x00\x00'
for p in range(2,isqrt(L)+1):
    if sieve[p]:sieve[p*p::p]=b'\x00'*((L-p*p)//p+1)
primes=[p for p in range(2,L+1) if sieve[p]]
@lru_cache(None)
def fac(N):
    out=[]
    for p in primes:
        if p*p>N:break
        while N%p==0:out.append(p);N//=p
    if N>1:out.append(N)
    return tuple(out)
@lru_cache(None)
def close(N):
    stack=deque(p for p in fac(N) if p not in (2,5));seen=set();h=0;t=0
    while stack:
        p=stack.popleft()
        if p in seen:return None
        seen.add(p)
        q=fac(p+1);h+=q.count(2);t+=q.count(5)
        stack.extend(r for r in q if r not in (2,5))
    den=prod(seen);num=prod(p+1 for p in seen)
    return frozenset(seen),h,t,F(num,den)

def divisors(n):return [d for d in range(1,n+1) if n%d==0 and n//d%2]
def floor5(x):
    n=5**x;h=0
    while 2**(h+1)<=n:h+=1
    return h

def mu(n):
    q=fac(n)
    return (-1)**len(q) if len(set(q))==len(q) else 0

def phi(n):return sum(1 for i in range(1,n+1) if all(i%p for p in set(fac(n))))

raw=json.load(open('verification.json'))
pairs=[];matches=set();full=set();proper=set();cnt=0
for a in range(1,37):
    A=close(2**a+1)
    if A is None:continue
    for e in range(1,17):
        if e%8==0:continue
        B=close(5**e+1)
        if B is None or A[0]&B[0] or A[3]*B[3]>=2:continue
        xs=[];ys=[]
        for c in divisors(a):
            s=close(2**c+1);x=fac(2**c+1).count(5)+s[2];h=c-s[1]
            assert s[0]<=A[0]
            assert (x,h)==(0,-1) if c==1 else x>=1 and h==floor5(x)
            xs.append([c,x])
        for f in divisors(e):
            s=close(5**f+1);x=f-s[2];h=s[1]
            assert s[0]<=B[0] and x>=1 and h==floor5(x)
            ys.append([f,x])
        pairs.append([a,e,xs,ys])
        for c,x in xs:
            for f,y in ys:
                s=close(2**c+1);t=close(5**f+1)
                value=F(2**c+1,2**c)*F(5**f+1,5**f)*s[3]*t[3]
                assert (value==2)==(x==y)
                cnt+=1
                if value==2:
                    n=2**c*5**f*prod(s[0]|t[0]);matches.add((c,f,n))
                    if (a,e)==(c,f):full.add((a,e,n))
                    else:proper.add((a,e,c,f,n))
assert pairs==raw['rows'] and cnt==raw['counts']['cut_pairs']
assert sorted(map(list,matches))==raw['exact_distinct_matched_cuts']
assert sorted(map(list,full))==raw['exact_full_solutions']
assert sorted(map(list,proper))==raw['proper_matched_cuts']
# Independent Mobius evaluation rather than quotient recursion.
ratio_count=0
for b in (1,2,4):
    F0={1:F(4,3),2:F(16,13),4:F(320,313)}[b]
    for d in range(3,1000,2):
        z=F(1);degree=0
        for f in range(1,d+1,2):
            if d%f:continue
            m=mu(d//f)
            degree+=m*b*f
            z*=F(5**(b*f)+1,5**(b*f))**m
        assert degree==b*phi(d)
        assert z<F0 and z<F(5**b-1,5**b-2)
        assert 2*F0/z>2
        ratio_count+=1
assert ratio_count==raw['five_normalized_ratio_controls']
# Scalar consistency verified directly via normalized budgets, not Q division.
def scalar(a,e,X):
    Y=floor5(X);T=F(5**X,2**Y)
    t2=T/F(1+F(1,2**a));t5=2/T/F(1+F(1,5**e))
    assert F(1)<t2 and t5>F(4,3) and t2*t5<2
    assert a-Y>=1 and e-X>=1 and X-1>=1 and Y-2>=1
    assert F(1+F(1,2**a))*F(1+F(1,5**e))*t2*t5==2
    assert X>=21 and e>=41 and a%4==2 and e%6==1
    assert a//2 in primes and e in primes
    assert all(e%(2*d)!=d for d in (5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38))
    assert all(e%l for l in (11497,18013,11071))
    return (a,e,X,Y)
fixed=[scalar(2*p,43,38) for p in primes if 47<=p<400]
variable=[]
for X in range(21,301):
    if 11*2**floor5(X)<10*5**X and 5*5**X<6*2**floor5(X):
        p=next(p for p in primes if p>floor5(X)//2)
        q=next(q for q in primes if q>max(41,X) and q%6==1)
        variable.append(scalar(2*p,q,X))
assert len(fixed)==raw['fixed_scalar_models'] and len(variable)==raw['variable_scalar_models']
assert list(fixed[0])==raw['scalar_example'] and list(variable[-1])==raw['largest_scalar_example']
print(json.dumps(dict(status='INDEPENDENT_MATCHED_TRANSFER_CONTROLS_ACCEPTED',compatible_pairs=len(pairs),cut_pairs=cnt,five_normalized_ratio_controls=ratio_count,fixed_scalar_models=len(fixed),variable_scalar_models=len(variable),exact_solutions=sorted(full)),indent=2,sort_keys=True))
