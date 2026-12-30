"""Certified long-chain bounds. Standard Python. All final quantities rounded upwards."""
from fractions import Fraction as F
from math import prod,factorial
from pathlib import Path
from itertools import accumulate
from functools import lru_cache
if not __debug__:raise RuntimeError("enable assertions")
root=Path(__file__).parent
Q=10**18
def ceil(x):return -(-x.numerator//x.denominator)
def ceildiv(n,d):return -(-n//d)
def primes(n):
    b=bytearray([1])*(n+1)
    for p in range(2,n+1):
        if not b[p]:continue
        yield p
        if p*p<=n:b[p*p::p]=bytes((n-p*p)//p+1)
def count(p,k):
    if p==2:return 1
    d=1;v=2
    while d<k and v!=1:
        d+=1;v=2*v%p
    return d
J=320
R=8
P=40000
UNIT=10**25
# If p^R fits in 2^l, selecting p costs l.
charges=[(p,(p**R-1).bit_length()) for p in primes(P)]
@lru_cache(None)
def constant(k):
    assert 3<=k<=12 and P>2**(k-1)
    # Factors at all primes with too few exclusions.
    return prod(max(F(1),F(p-count(p,k),p)*F(p,p-1)**k) for p,b in charges
                if p<=2**(k-1) and count(p,k)<k)
def sieve(m,k):
    assert R%2==0 and m>=20 and J>m+10 and 3<=k<=18
    d=(J*R)//2
    g=[UNIT]+[0]*d
    for p,b in charges:
        nu=count(p,k)
        for i in range(d,b-1,-1):
            g[i]+=g[i-b]*nu//(p-nu)
    G=list(accumulate(g))
    # Integrate the counting function of x-1. D=floor(2^((j-r)/2)).
    # D^2/t <= 2^-r. All chains meeting a prime <= D contribute at most D to the count.
    v=0
    for j in range(m,J):
        best=None
        for r in range(1,9):
            h=(j-r)*R//2
            # log 2 < 694/1000. sqrt bound 2^{-floor((j+r)/2)}.
            order=min(k,12)
            A=F((j-r-2)*69,200)**order/factorial(order)/constant(order)
            L=max(G[h],A*UNIT//1)
            value=ceildiv(1388*Q*((1<<r)+1)*UNIT,1000*(1<<r)*L)
            value+=ceildiv(1388*Q,1000*(1<<((j+r)//2)))
            if best is None or value<best:best=value
        v+=best
    # Integral-test tail j>=J using only the first h terms of the pattern.
    h=min(k,12)
    # log D >= (j-5)*.69/2 when r=3. Sum over j>=J.
    far=F(1388,1000)*F(9,8)*factorial(h)*constant(h)*F(200,69)**h/F((h-1)*(J-6)**(h-1))
    far+=F(8,1<<(J//2))
    return v,ceil(far*Q)
def read(name):
    head,prices,*data=(root/name).read_text().splitlines()
    _,m,first,last,u,wheel,extras,tests=head.split()
    assert int(u)==Q and len(data)==int(last)-int(first)+1
    prices=list(map(int,prices.split()[1:]))
    assert prices[0]==1
    for j,line in enumerate(data,int(first)):
        k,n,x,y,*a=map(int,line.split())
        assert j==k and len(prices)==len(a) and 0<=x<=y<=2**int(m)
        assert n<=int(tests) and a==sorted(a,reverse=True)
        yield k,int(m),dict(zip(prices,a))
if __name__=='__main__':
    for f in ('w3.log','w4.log','w6.log','w10.log'):
        for k,m,a in read(f):
            near,far=sieve(m,k)
            powers=0  # included among the at most D exceptional chains
            print(k,m,powers,near,far,a[1],a[1]+powers+near+far,flush=True)
