"""Python 3, no dependencies. State (numerator,denominator,unused primes)."""
from functools import lru_cache
from math import isqrt
@lru_cache(None)
def prime(p):
    assert p >= 3 and p % 2
    return all(p % d for d in range(3, isqrt(p)+1, 2))

def advance(a,b,u,r,X,H,N,ban):
    choices=[(1,(),0)]
    for v in u:
        choices += [(d*v,w+(v,),k) for d,w,k in choices if d*v<=X]
    for d,w,k in choices:
        if k<r and d*3<=X:choices.append((3*d,w,k+1))
    states=[(a,b,u,r)]
    for d,w,k in choices:
        z=2*d
        while z<=X+1:z*=2
        p=z-1
        if p>2*X or p<=3 or p in ban or not prime(p):continue
        states += [(c*(p+1),e*p,tuple(v for v in t if v not in w)+(p,),s-k)
                   for c,e,t,s in states if k<=s and all(v in t for v in w)
                   and H*c*(p+1)<N*e*p]
    for c,e,t,s in states:
        if (N*e-H*c)*2*X <= N*e*(2*len(t)+2*s+4):yield c,e,t,s

def check(d,ban=(),limit=40):
    N=3**d
    H=1<<(N.bit_length()-1)
    B=[(1,1,(),d)]
    for j in range(1,limit):
        B=[s for a,b,u,r in B for s in advance(a,b,u,r,1<<j,H,N,ban)]
        print(d,j+1,len(B),flush=True)
        if not B:break
    assert not B
