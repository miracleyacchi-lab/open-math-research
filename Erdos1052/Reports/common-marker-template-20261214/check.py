#!/usr/bin/env python3
"""Exact regressions only; not a proof of the external complexity theorem."""
from fractions import Fraction as Q
from itertools import product
from math import prod, isqrt
from collections import Counter

C = Counter()
def value(bits):
    return sum((Q(b, 2**i) for i,b in enumerate(bits,1)), Q(0))
def complexity(bits,k):
    return len({bits[i:i+k] for i in range(len(bits)-k+1)})
def pure(p,q):
    if (q+1)%p: return False
    m=(q+1)//p
    return m>=2 and m&(m-1)==0

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

# Exhaustive binary prefixes. Chains here are synthetic integer recurrences.
for H in range(1,10):
    for bits in product((0,1),repeat=H):
        for p0 in (3,5,11):
            hs=[i for i,b in enumerate(bits,1) if b]
            p=p0; old=0; F=Q(p+1,p)
            for h in hs:
                p=2**(h-old)*p-1; old=h; F*=Q(p+1,p)
            assert Q(p,2**old)==p0-value(bits)
            assert F==Q(p0+1)/(p0-value(bits))
            C['synthetic_telescopes']+=1
        for s in range(H+1):
            tail=bits[s:]; shifted=value(tail)
            assert shifted==2**s*(value(bits)-value(bits[:s]))
            assert value(tuple(1-b for b in tail))==1-Q(1,2**len(tail))-shifted
            C['shift_complement']+=1
            for i in range(len(tail)):
                edit=tail[:i]+(1-tail[i],)+tail[i+1:]
                assert value(edit)-shifted==Q(1-2*tail[i],2**(i+1))
                C['single_edits']+=1
        for h in range(H+1):
            for k in range(1,h+1):
                assert complexity(bits[:h],k)<=complexity(bits,k)
                C['complexity_truncation']+=1

# Exact affine permutation returns for periodic pure multipliers at odd primes.
for r in (3,5,7,11,13,17,19,23,29,31):
    for d in range(1,5):
        for heights in product(range(1,5),repeat=d):
            x=0
            for j in range(1,r+1):
                for h in heights: x=(2**h*x-1)%r
                if x==0: break
            assert x==0 and j<=r
            C['modular_returns']+=1

# Five actual known examples. Construct actual unique-child paths, split non-dyadic edges.
examples=[(1,{3:1}),(2,{3:1,5:1}),(1,{3:2,5:1}),
          (6,{3:1,5:1,7:1,13:1}),
          (18,{3:1,5:4,7:1,11:1,13:1,19:1,37:1,79:1,109:1,157:1,313:1})]
for a,fac in examples:
    assert all(prime(p) for p in fac)
    F=prod(Q(p**f+1,p**f) for p,f in fac.items())
    assert F==Q(2**(a+1),2**a+1)
    P=sorted(p for p,f in fac.items() if f==1)
    chosen={}
    for p in P:
        ch=[q for q in P if (p+1)%q==0]
        if ch:
            q=min(ch); assert q not in chosen; chosen[q]=p
    segs=[]
    for p in P:
        if p in chosen.values(): continue
        path=[p]
        while path[-1] in chosen:
            q=chosen[path[-1]]
            if pure(path[-1],q): path.append(q)
            else: segs.append(path);path=[q]
        segs.append(path)
    assert sorted(sum(segs,[]))==P
    assert all(pure(p,q) for seg in segs for p,q in zip(seg,seg[1:]))
    for B in (4,16,64,256,1024,4096,16384,65536,262144):
        t=[p**f for p,f in fac.items() if p**f<=B]
        FB=prod(Q(x+1,x) for x in t)
        assert F-FB<=Q(4*len(segs),B)+Q(6,isqrt(B))
        if 2**a>=B:
            assert FB<2 and 2-FB<=Q(4*len(segs)+2,B)+Q(6,isqrt(B))
        C['actual_tail_snapshots']+=1
    C['actual_upn']+=1

# Trivial special case of the snapshot algorithm, J=0 and R0<=1: at B=64 none.
B=64
for t in (1,9,25,27,49):
    F=Q(1) if t==1 else Q(t+1,t)
    assert 2-F>Q(2,B)+Q(6,isqrt(B))
    C['empty_snapshot_demo']+=1

print(dict(sorted(C.items())))
