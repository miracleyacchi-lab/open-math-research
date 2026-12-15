#!/usr/bin/env python3
"""Exact sanity checks of corollary gates, not a proof or a tensor-rank computation."""
from math import isqrt
from random import Random

def f(t, L):
    return t*(L-t+1)
def canonical(a,L,E):
    lo,hi=0,a
    while hi-lo>1:
        m=(lo+hi)//2
        if f(m,L)<=E:
            lo=m
        else:
            hi=m
    return lo
def positive(a,b,c,h):
    L=a+b-2
    E=a*b*L//(L+c)
    assert f(h,L)<=E and L<=h*h-5*h+1 and 21<=h<a
    t=canonical(a,L,E)
    d=E-f(t,L)
    assert t>=h and (d==0 or 0<d<=L-2*t-1<=t*(t-7))
def short(a,b,c):
    assert a>=110 and b>a-1 and b<c<a+b-2 and 4*b<=a*a-24*a
    if b<=4*a:
        h=7*a//24
    elif 8*b<a*a:
        h=2*a//5
    else:
        h=a//2-2
    positive(a,b,c,h)
def all_c(a,b,c,near):
    L=a+b-2
    h=isqrt(L)
    h+=int(h*h<L)+3
    positive(a,b,c,h)
    if near:
        assert a>=22500 and 10*b<=11*a and c<100*a
    else:
        assert 10*b>=11*a and a**4>=6400*b**3 and a*c<50*b*b
def negative(a,b,c,s):
    L=a+b-2
    E=a*b*L//(L+c)
    assert b<c<L and (a-2*s)*b>=2*s*(a-2)+2
    W=s*(s-1)
    assert L<=(s//2-3)*W and s>=60
    assert s*L<E<f(s+1,L) and f(s,L)<=E
    Y=E-s*L
    assert Y*Y+2*W*Y<=(s//2-1)*L*W
rng=Random(1215)
counts=[0,0,0,0]
for a in list(range(110,500))+[rng.randrange(500,10000) for _ in range(1000)]:
    lim=(a*a-24*a)//4
    for b in {a,4*a,4*a+1,a*a//8-1,a*a//8,a*a//8+1,lim,rng.randrange(a,lim+1)}:
        if a<=b<=lim:
            for c in (b+1,a+b-3):
                short(a,b,c)
                counts[0]+=1
for a in range(22500,32500):
    b=rng.randrange(a,11*a//10+1)
    for c in (b+1,100*a-1):
        all_c(a,b,c,True)
        counts[1]+=1
for _ in range(10000):
    a=rng.randrange(9000,1000000000)
    b=rng.randrange((11*a+9)//10,a*max(2,isqrt(isqrt(a)))+1)
    if 6400*b**3<=a**4:
        for c in (b+1,(50*b*b-1)//a):
            all_c(a,b,c,False)
            counts[2]+=1
for a in range(121,5000):
    s=(a-1)//2
    w=s*(s-1)
    low=(2*s*(a-2)+2+a-2*s-1)//(a-2*s)
    high=(s//2-3)*w-a+2
    for b in {low,high,rng.randrange(low,high+1)}:
        for c in (b+1,a+b-3):
            negative(a,b,c,s)
            counts[3]+=1
print(dict(zip(("short","near_all_c","aspect_all_c","negative"),counts)))
