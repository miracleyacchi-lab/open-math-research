"""Finite checks of the direct-supplier bounds. No primality heuristics."""
from math import gcd, prod, isqrt
from collections import Counter
assert __debug__
def factor(n):
    f=Counter()
    d=2
    while d*d<=n:
        while n%d==0:
            n//=d
            f[d]+=1
        d+=1
    if n>1:f[n]+=1
    return f

def divisors(n):
    ans=[1]
    for p,e in factor(n).items():
        ans=[a*p**i for i in range(e+1) for a in ans]
    return sorted(ans)

def v2(n):
    return (n&-n).bit_length()-1

def test(b,e,X,D,xs):
    assert D%2 and len(set(xs))==len(xs)
    ds=[d for d in divisors(2*e) if e%d]
    t=Counter()
    for x in xs:
        assert X<=x<2*X and (x+1)%D==0 and pow(b,e,x)==x-1
        d=next(d for d in ds if pow(b,d//2,x)==x-1)
        assert (x-1)%d==0 and gcd(D,d)==1
        t[d]+=1
        if (x+1)%b==0 and b%8==7:
            assert x%4==1 and v2(x-1)==1+v2(e)
    for d,c in t.items():
        assert c<=1+X//(D*d)
        assert X**c<=b**(d//2)+1
    return len(xs)

for n in [6,60,90,87360,146361946186458562560000]:
    f=factor(n)
    a=f[2]
    K=sum(f.values())-2*len(f)+3
    assert prod(p**e+1 for p,e in f.items())==2*n
    for b,e in f.items():
        assert len(divisors(e>>v2(e)))<=sum(factor(b**e+1).values())<=K+2
    seen=0
    for x,e in f.items():
        if x==2 or e>1:continue
        ((b,j),)=[(b,j) for b,j in f.items() if pow(b,j,x)==x-1]
        for D in divisors((x+1)>>v2(x+1)):
            seen+=test(b,j,1<<(x.bit_length()-1),D,[x])
    print('solution',n,'a',a,'K',K,'parent checks',seen)
primes=[p for p in range(3,2048) if all(p%d for d in range(2,isqrt(p)+1))]
groups=hits=returns=0
for b in [2,3,5,7,11,13,23,31,47,71,79,103]:
    for e in list(range(1,101))+[120,180,210,315,360,420,840,945,1260,2520]:
        z={}
        for x in primes:
            if pow(b,e,x)!=x-1:continue
            if b%8==7 and (x+1)%b==0:returns+=1
            for D in divisors((x+1)>>v2(x+1)):
                z.setdefault((1<<(x.bit_length()-1),D),[]).append(x)
        for (X,D),xs in z.items():
            hits+=test(b,e,X,D,xs)
            groups+=1
print('intervals with prescribed divisibility',groups,'tests',hits,'return edges (7 mod 8)',returns)
assert returns>0 and groups>1000
