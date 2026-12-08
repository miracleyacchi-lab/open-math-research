#!/usr/bin/env python3
"""Independent exact arithmetic controls of new terminal-denominator reduction.
This is finite regression, NOT a proof of a universal bound or H2 solution.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt
import json


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def factor(n):
    out = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


@lru_cache(None)
def tree(p):
    if not prime(p) or p in (2, 5): return None
    ff = factor(p + 1)
    if any(v != 1 for q,v in ff.items() if q not in (2,5)): return None
    kids = tuple(q for q in ff if q not in (2,5))
    used = {p}
    for q in kids:
        t = tree(q)
        if t is None or used.intersection(t[0]): return None
        used.update(t[0])
    return frozenset(used), kids


def paths(p):
    kids=tree(p)[1]
    if not kids:
        yield (p, 1)
    else:
        for q in kids:
            for suffix in paths(q):
                yield (p,) + suffix


def exact_path(path):
    x = Fraction(1)
    r = path[0]
    T = 1
    shadows = [x]
    multipliers = []
    for p,q in zip(path,path[1:]):
        assert q == 1 or (prime(q) and p > q)
        m=(p+1)//q
        assert m*q == p+1 and m >= 2 and m % 2 == 0
        x = (x+1)/m
        T *= m
        assert 0 < x <= 1 and x.denominator == T//gcd(r-1,T)
        multipliers.append(m)
        shadows.append(x)
    D = x.denominator
    assert D >= 2
    assert path[-2] <= 2*D-1
    assert all(s.denominator <= D and D % s.denominator == 0 for s in shadows)
    assert all(m <= 2*D for m in multipliers)
    # Independently reverse every non-leaf edge, including the integer shadow.
    p0 = path[-2]
    y0 = shadows[-2]
    den = y0.denominator
    z = y0.numerator
    z_initial = z
    c = den*p0 - z_initial
    prodmult = 1
    p = p0
    for m in reversed(multipliers[:-1]):
        pp = m*p-1
        zz = m*z-den
        assert 1<=zz<=den and pp>p and prime(pp)
        prodmult *= m
        assert zz == den*pp - c*prodmult
        p,z=pp,zz
    assert p == r
    return D


def prime_shadows(N):
    """Fully exhaustive small reversed PRIME shadows, not E forests."""
    initial=[]
    for p in range(3,2*N,2):
        if not prime(p): continue
        for d in range(1,N+1):
            for z in range(1,d+1):
                if gcd(z,d) != 1: continue
                x=Fraction(z,d)
                if ((x+1)/(p+1)).denominator <= N:
                    initial.append((p,z,d,0))
    count=0
    maxq=0
    maxdepth=0
    stack=list(initial)
    while stack:
        q,z,d,depth=stack.pop()
        count+=1
        assert count < 100_000
        maxq=max(maxq,q)
        maxdepth=max(maxdepth,depth)
        for m in range(2, 2*d//z+1,2):
            znew = m*z-d
            qnew = m*q-1
            if 1<=znew<=d and prime(qnew):
                assert 2<=m<=2*N and qnew>q
                stack.append((qnew,znew,d,depth+1))
    return dict(N=N,initial=len(initial),states=count,max_prime=maxq,max_edges=maxdepth)


# Verify unique incoming property in normalized T-free state graphs.
unique_checks = 0
for d in range(1,15):
    primes=[q for q in range(2,2*d+1) if prime(q)]
    for mask in range(1<<len(primes)):
        T={q for i,q in enumerate(primes) if mask & (1<<i)}
        incoming={}
        for u in range(1,d+1):
            if any(u%q==0 for q in T): continue
            for m in range(2,2*d//u+1):
                f=factor(m)
                if any(q not in T for q in f): continue
                v=m*u-d
                if 1<=v<=d and not any(v%q==0 for q in T):
                    assert v not in incoming or incoming[v] == (u,m)
                    incoming[v]=(u,m)
                    unique_checks += 1

count=dict(local_roots=0,local_paths=0,real_rows=0,
           rational_shadow_edges=0,both_even_odd_termini=0)
Dvals=[]
seen_parity=set()
for root in range(3,15001,2):
    if tree(root) is None: continue
    count['local_roots']+=1
    for path in paths(root):
        d=exact_path(path)
        count['local_paths']+=1
        count['real_rows']+=len(path)-1
        count['rational_shadow_edges']+=max(0,len(path)-2)
        seen_parity.add(d%2)
        Dvals.append(d)
assert seen_parity == {0,1}
count['both_even_odd_termini']=len(seen_parity)

exhaustive=[prime_shadows(N) for N in range(2,15)]
assert max(x['max_edges'] for x in exhaustive) >= 3
assert unique_checks > 0

# Known exact E examples in the relevant squarefree-ordinary class.
examples=[]
for n in [60,87360,146361946186458562560000]:
    ff=factor(n)
    a,e=ff[2],ff[5]
    assert all(ex==1 for p,ex in ff.items() if p not in (2,5))
    star=1
    for p,ex in ff.items(): star *= p**ex + 1
    assert star==2*n
    roots=[p for p in factor(2**a+1) if p!=5]
    ds=[]
    for p in roots:
        pp=list(paths(p))
        ds.append((p,min(exact_path(path) for path in pp)))
    D=max([2]+[val for _,val in ds])
    five_roots=[p for p in factor((5**e+1)//2) if p not in (2,5)]
    ds5=[]
    for p in five_roots:
        ds5.append((p,min(exact_path(path) for path in paths(p))))
    D5=max([2]+[val for _,val in ds5])
    examples.append(dict(n=str(n),a=a,e=e,dyadic_roots=ds,five_roots=ds5,D2=D,D5=D5))
assert [ex['D2'] for ex in examples]==[2,4,40]
assert [ex['D5'] for ex in examples]==[2,2,40]

print(json.dumps(dict(status='PASS',counts=count,
                      normalized_unique_incoming_edges=unique_checks,
                      small_N_exhaustive=exhaustive,
                      known_E_examples=examples,
                      scope='finite local trees + exact rational graph; no H2 witness and no full proof by enumeration'),indent=2,sort_keys=True))
