"""Exact certificate for the terminal 3-transfer obstruction; Python 3.9+, stdlib."""
from math import isqrt, lcm

def prime(p):
    return p>1 and all(p%i for i in range(2,isqrt(p)+1))

def order(a,p,n):
    assert pow(a,n,p)==1
    for q in range(2,n+1):
        if n%q==0 and prime(q): assert pow(a,n//q,p)!=1

for p,x,n in [(31,25,3),(601,25,6),(390001,625,6)]:
    assert prime(p); order(x,p,n)
for p,N in [(31,5),(601,25),(390001,16250)]:
    order(2,p,N)
print('orders and primality verified')

def T(k,j,p):
    return (3*pow(2,j,p)-pow(2,k,p)-1)%p

for b,p,n in [(2,601,25),(4,390001,16250)]:
    # Some r | d is 1 mod 3. Then Q = 1 modulo p and 601.
    M=lcm(n,25,4*5**b)
    log={pow(2,j,p):j for j in range(n)}
    assert len(log)==n
    allowed=[]
    for k in range(1,M,2):
        j0=log.get((pow(2,k,p)+1)*pow(3,-1,p)%p)
        if j0 is None:continue
        for j in range(j0,M,n):
            if T(k,j,601) or T(k,j,5**b):continue
            allowed.append((k,j,T(k,j,5**(b+1))))
    assert allowed==[(1,0,0),(M-1,M-1,0)]
    print('plus',b,M,allowed)

for v in [-2,-1,1,2]:
    out=[]
    for s in range(25):
        for k in range(1,100,2):
            for j in range(100):
                if T(k,j,25):continue
                if all((1+pow(2,s,p)*T(k,j,p)-pow(25,v,p))%p==0 for p in [31,601]):
                    out.append((s,k,j,T(k,j,125)))
    assert out==([(3,3,27,50),(6,97,24,100)] if v==1 else [])
    print('minus',v,out)
print('PASS')

