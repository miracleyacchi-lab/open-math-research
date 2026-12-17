from fractions import Fraction as F
from itertools import product
from math import isqrt
from random import Random

def prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p)+1))

def v2(x):
    n=0
    while x%2==0:
        n+=1; x//=2
    return n

# All small-defect edges, independently enumerate backwards by odd part.
edges=cycles=0
for A in range(1,200,2):
    states=range(1,A+1,2)
    forward={(d,(1<<h)*d-A,h) for d in states for h in range(1,(2*A).bit_length()+1) if 1 <= (1<<h)*d-A <= A}
    backward={((A+d1)//(1<<v2(A+d1)),d1,v2(A+d1)) for d1 in states}
    assert forward==backward
    edges+=len(forward)
    parent={y:(x,h) for x,y,h in forward}
    assert len(parent)==len(forward)
    for y in states:
        seen={}; x=y; word=[]
        while x not in seen:
            seen[x]=len(word)
            x,h=parent[x]; word.append(h)
        loop=word[seen[x]:][::-1]
        assert 1<=len(loop)<=(A+1)//2
        # Affine loop modulo a prime: direct repetition and composed map.
        if seen[x]==0:
            cycles+=1
            for p in (3,7,11,31):
                U,B=1,0
                for h in loop:
                    U=U*(1<<h)%p; B=((1<<h)*B+1)%p
                z1=z2=0
                for j in range(1,p+1):
                    for h in loop:z1=((1<<h)*z1-1)%p
                    z2=(U*z2-B)%p
                    assert z1==z2
                    if z1==0:break
                else:raise AssertionError('no return')
print('small-defect edges',edges,'cycle-state tests',cycles)

# Exact high-defect floor and growth bound: abstract valid states, not UPNs.
rng=Random(1052); high=window=0
for _ in range(4000):
    A=rng.randrange(1,200,2); p=rng.randrange(3,200,2)
    k=(A*p).bit_length()-1; d=A*p-(1<<k)
    if d<=A: continue
    K=4*rng.randrange(1,8)+10
    floor=F(d-A,1<<k); p0=p; k0=k
    for j in range(1,9):
        h=rng.randrange(1,8); q=(1<<h)*p-1
        if q*F(d,1<<k)>K:break
        d1=(1<<h)*d-A; k1=k+h
        assert d1==A*q-(1<<k1)
        assert F(d1,1<<k1)==F(A*q,1<<k1)-1
        assert F(d1,1<<k1)>floor
        assert q<=K/floor and q<K*A*p0
        assert q>=1+(1<<j)*(p0-1)
        assert (1<<j)<2*K*A
        p,k,d=q,k1,d1; window+=1
    high+=1
print('high-defect starts',high,'window-valid updates',window)

# Finite prime runs for small starts. Bound is deliberately much larger.
# Primality checked only in these small synthetic cases, with no UPN claim.
prime_runs=0
for A in range(1,40,2):
  for p in (3,7,11,13,17,19,23,31):
    k=(A*p).bit_length()-1; d=A*p-(1<<k)
    if not (0<d<(1<<k)):continue
    K=4*k+10
    cap=((A+1)//2)*p+(2*K*A).bit_length()
    def rec(x,k,d,j):
        global prime_runs
        prime_runs+=1
        assert j<=cap
        if j==5:return
        for h in range(1,6):
            q=(1<<h)*x-1
            if q>100000 or not (1<q*F(d,1<<k)<=K):continue
            d1=(1<<h)*d-A
            if d1<=0 or not prime(q):continue
            rec(q,k+h,d1,j+1)
    rec(p,k,d,0)
print('synthetic prime-run prefixes',prime_runs)

# Independent arithmetic for the ray normalisation and arbitrary-prefix gap.
ray_tests=0
for _ in range(800):
  starts=[rng.randrange(3,30,2) for _ in range(rng.randrange(1,5))]
  data=[]
  for p in starts:
    H=0; P=p; terms=[]; vals=[(H,P)]
    for i in range(8):
        h=rng.randrange(1,6); H+=h; P=(1<<h)*P-1; terms.append(F(1,1<<H)); vals.append((H,P))
        assert F(P,1<<H)==p-sum(terms)
    data.append(vals)
  ns=[rng.randrange(0,8) for _ in starts]
  from math import prod
  prefix=prod(F(vals[n][1],1<<vals[n][0]) for vals,n in zip(data,ns))
  limit=prod(F(vals[-1][1],1<<vals[-1][0]) for vals in data)
  S=sum(vals[n][0] for vals,n in zip(data,ns)); V=limit.denominator
  assert prefix-limit>=F(1,V*(1<<S))
  upper=sum(F(2*prod(starts[:i]+starts[i+1:]),1<<vals[n+1][0]) for i,(vals,n) in enumerate(zip(data,ns)))
  assert prefix-limit<=upper
  ray_tests+=1
print('ray normalisation/gap tests',ray_tests)
print('PASS; finite synthetic regression only')
