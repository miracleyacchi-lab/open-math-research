"""Exact integer helpers for the two-source upper-bound report."""
from math import isqrt,gcd
from fractions import Fraction
P=720720
FILTERS=((7,6,2),(17,16,10),(23,22,20),(73,72,64),(79,39,10),(89,44,40),(113,112,12),(127,42,18),(281,140,26),(463,462,118),(617,616,204),(881,440,192),(911,455,345),(937,936,32),(991,495,317))
def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def vp(n,p):
    assert n>0
    v=0
    while n%p==0:n//=p;v+=1
    return v
def ceildiv(a,b):return -(-a//b)
def ceilroot(n):return isqrt(n)+int(isqrt(n)**2<n)
def rcap(K,odd_e=False):
    p=1;r=0;q=3
    while True:
        if q!=5 and (not odd_e or q%6==1) and prime(q):
            if p*q>K:return r,p,q
            p*=q;r+=1
        q+=2

def params(K,b):
    r,_,_=rcap(K); l=0;t=1
    while t<K:t*=5;l+=1
    A0=ceildiv(r*(r+2*l),2); U=ceilroot(A0)
    H0,W0={2:(4,0),4:(6,1)}[b]
    B2=2*W0+H0+4+r+K.bit_length() # twice B in proof
    return r,l,A0,U,B2

def quadratic_cap(K,b):
    r,l,A,U,B2=params(K,b)
    def ok(n):
        delta=40*n-21*B2
        return delta<=0 or delta*delta<(21*(2*U+3))**2*n
    lo=0;hi=1
    while ok(hi):hi*=2
    while hi-lo>1:
        mid=(lo+hi)//2
        if ok(mid):lo=mid
        else:hi=mid
    assert ok(lo) and not ok(lo+1)
    return lo

def no_leaf_cap(K,b):
    r,l,A,U,B2=params(K,b)
    H0,W0={2:(4,0),4:(6,1)}[b]
    B2=2*W0+H0+2+r+K.bit_length()
    def ok(n):
        z=2*n-B2
        return z<=0 or z*z<4*A*n
    lo=0;hi=1
    while ok(hi):hi*=2
    while hi-lo>1:
        mid=(lo+hi)//2
        if ok(mid):lo=mid
        else:hi=mid
    return lo

def wheel():
    a=bytearray(P+1);a[2::2]=b'\1'*(P//2)
    for p,o,r in FILTERS:
        assert prime(p) and P%o==0 and pow(5,o,p)==1 and 2*pow(5,r,p)%p==1
        a[r::o]=b'\0'*((P-r)//o+1)
    return a
