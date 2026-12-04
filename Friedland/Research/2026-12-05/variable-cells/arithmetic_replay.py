"""Exact arithmetic replay; not a proof of the geometry or all-format coverage."""
from math import gcd

def pos(x): return max(0,x)

def local_rank(w,c,s,u,v):
    n=s+v
    if s>w:
        k=pos(2*w-s); N=k*pos(c-n)
        return 2*w*c-N+min(N,min(2,k)*u)
    f=w-s; p=pos(c-n); q=pos(2*c-n); N=s*p+f*q
    R=min(N,2*u)
    if n==1 or s==1: R=min(R,u+f*(c-1))
    if q==1: R=min(R,u)
    return 2*w*c-N+R

if __name__=="__main__":
    for i in range(10000):
        p=2*i+3
        a=4*p+14; b=p*(p+4); c=(p+2)**2
        n=p*(p+2); r=a*n//2
        assert 2*r==a*n and r*(a+b+c-2)==a*b*c
        assert 2<=n<=b<=c and all(r%x for x in (a,b,c))
        A,B,C=sorted((a,b,c)); assert C<=(A-1)*(B-1)
        assert local_rank(b,c,n,r-n,0)==2*b*c
        d=i+3; Q=d*d-1
        a=Q*(3*d-2); b=2*d; c=a+4*d-2; r=a*d+Q
        assert r*(a+b+c-2)==a*b*c
        assert a//gcd(a,r)==3*d-2
        assert b//gcd(b,r)==(d if d%2 else 2*d)
        assert c//gcd(c,r)==d
    assert local_rank(6,9,4,24,0)==108
    print("20000 family arithmetic checks passed")
