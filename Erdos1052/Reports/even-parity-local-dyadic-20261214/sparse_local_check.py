"""Synthetic arithmetic regression of the local sparse bound; no UPN claim."""
from itertools import product
from random import Random
from math import prod
from collections import Counter
rng=Random(1052)
C=Counter()
def v2(x):
    assert x!=0
    return (abs(x)&-abs(x)).bit_length()-1

def build(depth):
    # Each compressed node is (unit-chain length, h, w, child nodes).
    return (rng.randrange(0,8),rng.randrange(1,7),rng.randrange(0,5),
            [build(depth-1) for _ in range(rng.randrange(0,3))] if depth else [])

def evaluate(node):
    ell,h,w,children=node
    vals=[evaluate(c) for c in children]
    return 1+2**ell*(2**h*5**w*prod(vals)-2)

def expand(node):
    ell,h,w,children=node
    terms=[(ell+h,5**w)];m=1;W=w
    for c in children:
        s,k,z=expand(c);m+=k;W+=z
        terms=[(a+b,u*v) for a,u in terms for b,v in s]
    terms=[(0,1),(ell+1,-1)]+terms
    assert len(terms)<=3**m and all(abs(c)<=5**W for _,c in terms)
    assert sum(c*2**k for k,c in terms)==evaluate(node)
    return terms,m,W

def test(terms,t,m,W):
    D=sum(c*2**k for k,c in terms);assert D%3==0 and D!=1
    v=v2(D-1);assert v>=t
    H=(1+3*len(terms)*5**W-1).bit_length()
    assert v<=(len(terms)+1)*H
    assert v<=(3**m+1)*(3**(m+1)*5**W).bit_length()
    kprev=0;prefix=-1
    for k,c in sorted(terms):
        assert prefix%3==2
        assert prefix%2**min(k,v)==0
        assert min(k,v)<=kprev+H
        prefix+=c*2**k;kprev=k
        C['prefix']+=1
    assert prefix==D-1;C['bound']+=1
for _ in range(1500):
    nodes=[build(rng.randrange(0,4)) for _ in range(rng.randrange(0,4))]
    w=rng.randrange(0,8);terms=[(0,3*5**w)];m=0;W=w
    for n in nodes:
        s,k,z=expand(n);m+=k;W+=z
        terms=[(a+b,u*v) for a,u in terms for b,v in s]
    assert len(terms)<=3**m
    assert sum(c*2**k for k,c in terms)==3*5**w*prod(evaluate(n) for n in nodes)
    test(terms,0,m,W)
print(dict(C),'PASS')
