"""Finite exact checks of fork and five-adic formulas; NOT an E/H2 search."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd, prod
import json

def factors(n):
    f = {}
    q = 2
    while q*q <= n:
        while n%q == 0:
            f[q] = f.get(q, 0)+1
            n //= q
        q = 3 if q == 2 else q+2
    if n>1: f[n] = f.get(n, 0)+1
    return f

def v(n,q):
    t=0
    while n%q == 0:
        t+=1;n//=q
    return t

def isprime(n): return n>1 and factors(n)=={n:1}

@lru_cache(None)
def tree(p):
    if p in (2,5) or not isprime(p): return None
    f=factors(p+1)
    kids=tuple(q for q in f if q not in (2,5))
    if any(f[q]!=1 for q in kids): return None
    used={p}
    for q in kids:
        T=tree(q)
        if T is None or used.intersection(T[0]): return None
        used.update(T[0])
    return frozenset(used),kids

def paths(p):
    kids=tree(p)[1]
    if not kids: yield (p,1)
    for q in kids:
        for tail in paths(q): yield (p,)+tail

def terminal(path):
    x=Fraction(1)
    root=path[0]
    T=1;W=0
    for p,q in zip(path,path[1:]):
        m=(p+1)//q
        assert m*q==p+1 and m%2==0
        x=(x+1)/m
        T*=m; W+=v(m,5)
        assert x.denominator==T//gcd(root-1,T)
    assert v(x.denominator,5)==max(0,W-v(root-1,5))
    if root%5!=1: assert W==v(x.denominator,5)
    return x.denominator

counts=dict(roots=0,paths=0,forks=0,pairs=0)
for r in range(3,10001,2):
    if tree(r) is None: continue
    counts['roots']+=1
    ps=list(paths(r)); ends={p:terminal(p) for p in ps}
    counts['paths']+=len(ps)
    for p in tree(r)[0]:
        children=tree(p)[1]
        if len(children)<2: continue
        counts['forks']+=1
        for i,j in combinations(children,2):
            for u,Du in ends.items():
                if p not in u or i not in u or u.index(i)!=u.index(p)+1:continue
                for w,Dw in ends.items():
                    if p not in w or j not in w or w.index(j)!=w.index(p)+1:continue
                    assert 2*Du*Dw >= (p+1)*prod(q for q in children if q not in (i,j))
                    counts['pairs']+=1

fermat=[]
for k in range(2,6):
    F=(1 << (1 << k))+1
    fac=factors(F)
    assert F%5==2 and any(p%5!=1 for p in fac)
    assert all((p-1)%(1 << (k+2))==0 for p in fac)
    fermat.append([k,list(fac),[p for p in fac if p%5!=1]])
print(json.dumps({'status':'PASS','counts':counts,'fermat':[{'k':k,'primes':p,'nonone_mod5':q} for k,p,q in fermat], 'scope':'finite local trees, not complete E witnesses'}))