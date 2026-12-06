# Independent: inverse computed by lifting bits, digit changes by direct scans.
from random import Random
from math import prod
import json

def digits(x,m): return [(x>>j)&1 for j in range(m)]
def ch(ds): return sum(a!=b for a,b in zip(ds,ds[1:]))
def inverse(c,e,m):
    x=0
    for k in range(m):
        if (c*x-e)%(1<<(k+1)): x+=1<<k
    assert (c*x-e)%(1<<m)==0
    return x

def maxrun(ds):
    b=1; cur=1
    for x,y in zip(ds,ds[1:]):
        cur=cur+1 if x==y else 1;b=max(b,cur)
    return b
n=0
for c in range(3,100,2):
    for e in [-1,1]:
        for m in [1,2,3,5,8,13,21,34,55,89,144,233]:
            x=inverse(c,e,m);d=digits(x,m)
            assert 2**maxrun(d)<=c+1
            n+=1
r=Random(7717); mcount=0
for _ in range(10000):
    m=r.randrange(1,300); L=r.randrange(1,35); x=0
    for j in range(L):
        p=r.randrange(0,2*m);s=r.choice([-1,1]);y=(x+s*2**p)%2**m
        assert abs(ch(digits(x,m))-ch(digits(y,m)))<=2
        x=y;mcount+=1
    assert ch(digits(x,m))<=2*L
print(json.dumps({'lifted_inverse_checks':n,'signed_updates':mcount,'signed_sums':10000},sort_keys=True,indent=2))
