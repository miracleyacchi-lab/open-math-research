"""Finite arithmetic regressions only. The all-size proof does not depend on them."""
from fractions import Fraction as Q
from functools import cache
from math import prod
from collections import Counter

def fac(n):
    out=Counter()
    p=2
    while p*p<=n:
        while n%p==0:
            out[p]+=1
            n//=p
        p+=1
    if n>1: out[n]+=1
    return out

def divisors(n):
    a=[1]
    for p,k in fac(n).items():
        a=[x*p**i for x in a for i in range(k+1)]
    return sorted(a)

@cache
def packet(B,d):
    return (B**d+1)//prod(packet(B,t) for t in divisors(d) if t<d)

def groups(N,q):
    b=N&-N; u=N//b
    if q==1:
        yield (1,),b,1
        return
    k=fac(u)[q]
    for f in divisors(u//q**k):
        yield (f,q*f),b*q,f
        for j in range(2,k+1): yield (q**j*f,),b,q**j*f

def scale(bp,dp):
    return bp*dp//prod(fac(dp))

def profile(N):
    u=N//(N&-N)
    T=len(divisors(u))
    r=max(1,len(fac(u)))
    for q in list(fac(u)) or [1]:
        gs=list(groups(N,q))
        assert sorted(d for ind,bp,dp in gs for d in ind)==divisors(u)
        block=prod(scale(bp,dp) for _,bp,dp in gs)
        if q==1 or q**fac(u)[q]==max(p**j for p,j in fac(u).items()):
            assert block**(3*r)>=N**T
            if all(k==1 for k in fac(u).values()): assert block**(2*r)>=N**T
        for p,j in fac(N).items():
            k=fac(u)[q]
            if p==2: expected=Q(len(gs)*j)
            elif p==q: expected=T*Q(2+k*(k-1),2*(k+1))
            else: expected=len(gs)*Q(j*(j-1),2*(j+1))
            assert sum(fac(scale(bp,dp))[p] for _,bp,dp in gs)==expected
        yield q,gs

counts=Counter()
for N in range(2,3001):
    for q,gs in profile(N):
        counts['axes']+=1; counts['groups']+=len(gs)
        if N<100:
            for B in (3,5,7):
                for ind,bp,dp in gs:
                    assert prod(packet(B**(N&-N),d) for d in ind)==packet(B**bp,dp)
                    counts['cyclotomic']+=1

for n in [6,60,90,87360,146361946186458562560000]:
    f=fac(n)
    assert prod(p**h+1 for p,h in f.items())==2*n
    for B,N in f.items():
        if B==2 or (N<2 and B!=5): continue
        hubs={2,B}|{p for p in f if f[p]>=2}
        for q,gs in profile(N):
            all_ordinary=set()
            for ind,bp,dp in gs:
                stack=[packet(B**bp,dp)]
                M=1; W=0; F=Q(1)
                while stack:
                    for p,h in fac(stack.pop()).items():
                        if p==B: W+=h
                        elif p in hubs: M*=p**h
                        else:
                            assert h==1 and p not in all_ordinary
                            all_ordinary.add(p)
                            F*=Q(p+1,p)
                            stack.append(p+1)
                assert F*packet(B**bp,dp)==M*B**W
                assert M>=2 and scale(bp,dp)<=M*M
                counts['actual_groups']+=1
print(dict(counts))
