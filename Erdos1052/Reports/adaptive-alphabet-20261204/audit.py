#!/usr/bin/env python3
"""Exact regressions for adaptive dyadic alphabet cap; not H2 proofs."""
import itertools, json, math
from fractions import Fraction as Q
from collections import Counter
from sympy import factorint, primerange, isprime

def vp(n,p):
    k=0
    while n%p==0: n//=p; k+=1
    return k

# Independent exhaustive finite-state check: a block is a maximal string
# with constant multiplier choice. The only possible residues are 1,2,3
# after the first step. Explore reachable (residue,last choice,blocks).
edges={r:[(h,(pow(2,h,5)*r-1)%5) for h in (1,3)
          if (pow(2,h,5)*r-1)%5 in (1,2,3)] for r in (1,2,3,4)}
assert edges=={1:[(1,1),(3,2)],2:[(1,3)],3:[(3,3)],4:[(1,2),(3,1)]}
seen=set(); todo=[(r,0,0) for r in (1,2,3,4)]
while todo:
    r,h,k=todo.pop()
    if (r,h,k) in seen:continue
    seen.add((r,h,k))
    assert k<=5
    for h2,s in edges[r]:todo.append((s,h2,k+(h2!=h)))
# All odd h in the two allowed classes induce the same table.
residue_checks=0
for h1 in range(1,61,4):
    for h3 in range(3,61,4):
        for r in (1,2,3,4):
            got=[(1 if h==h1 else 3,(pow(2,h,5)*r-1)%5) for h in (h1,h3) if (pow(2,h,5)*r-1)%5 in (1,2,3)]
            assert got==edges[r];residue_checks+=1
# A constant-multiplier affine map modulo its starting prime is a permutation.
period_checks=0; max_period=0
for p in primerange(3,1000):
    p=int(p)
    for h in range(1,32,2):
        m=pow(2,h,p); f=lambda r:(m*r-1)%p
        assert len({f(r) for r in range(p)})==p
        r=f(0); k=1
        while r!=0: r=f(r);k+=1;assert k<=p
        assert k<=p;max_period=max(max_period,k);period_checks+=1
# Path product telescope, independently comparing an exact rational product
# against the bound for all sequences of multipliers in a small box.
tail_checks=0
for p in range(3,50,2):
    for length in range(5):
        for ms in itertools.product((2,4,8),repeat=length):
            path=[p]
            for m in ms:path.append(m*path[-1]-1)
            for n in (1,2,3,7,19,49):
                tail=[q for q in path if q>n]
                if tail:
                    f=math.prod((Q(q+1,q) for q in tail),start=Q(1))
                    assert f<Q(tail[0]+1,tail[0]-1)<=1+Q(2,n)
                tail_checks+=1
# Verify the rational cutoff budget directly, without constructing towers.
cutoff_checks=0
for L,D,B in itertools.product(range(1,20),range(1,35),(1,2,5,16,125,1009)):
    N=64*L*B*D
    assert Q(8*L,N)+Q(6,N)<Q(1,B*D)
    assert N>=4*L
    cutoff_checks+=1
# Exact known examples in the single-5-hub squarefree-ordinary model.
known=[]
for n in (60,87360,146361946186458562560000):
    fac={int(p):int(k) for p,k in factorint(n).items()};a,e=fac[2],fac[5]
    P=set(fac)-{2,5}; assert all(fac[p]==1 for p in P)
    assert (2**a+1)*(5**e+1)*math.prod(p+1 for p in P)==2*n
    h={p:vp(p+1,2) for p in P};t={p:vp(p+1,5) for p in P}
    ch={p:set(factorint(p+1))-{2,5} for p in P}
    src=[set(factorint(2**a+1))-{2,5},set(factorint(5**e+1))-{2,5}]
    incoming=Counter(q for s in [*src,*ch.values()] for q in s)
    assert set(incoming)==P and set(incoming.values())=={1}
    def descend(s):
        out=set(s);todo=list(s)
        while todo:
            for q in ch[todo.pop()]:
                if q not in out:out.add(q);todo.append(q)
        return out
    D2,D5=map(descend,src);assert D2|D5==P and not D2&D5
    X=vp(2**a+1,5)+sum(t[p] for p in D2);H=1+sum(h[p] for p in D5)
    T2=Q(5**X,2**(H-1));T5=Q(2**H,5**X)
    assert 1<T2<2 and 1<T5<2 and T2*T5==2 and X<=min(a,e)
    assert math.prod((Q(p+1,p) for p in D2),start=Q(1))*(1+Q(1,2**a))==T2
    assert math.prod((Q(p+1,p) for p in D5),start=Q(1))*(1+Q(1,5**e))==T5
    even={p for p in P if t[p]==0 and h[p]%2==0};assert len(even)<=4
    for S in (P,D2,D5):
        for h1,h3 in itertools.product((1,5,9,13),(3,7,11,15)):
            K=sum(t[p]>0 or (t[p]==0 and h[p]%2==1 and h[p] not in (h1,h3)) for p in S)
            leaves={p for p in S if not ch[p]};regular={p for p in S if t[p]==0 and h[p] in (h1,h3) and len(ch[p])==1}
            exc=S-regular;events=set(exc)
            for hh in (h1,h3):
                v=[p for p in regular if h[p]==hh]
                if v:events.add(min(v))
            assert len(leaves)<=K+6 and len(events)<=2*K+14
            for p in regular:
                q=next(iter(ch[p])); assert p==2**h[p]*q-1
    known.append(dict(n=str(n),a=a,e=e,X=X,H=H,ordinary=len(P),pure_even=len(even)))
print(json.dumps(dict(residue_checks=residue_checks,reachable_states=len(seen),max_blocks=max(k for r,h,k in seen),period_checks=period_checks,max_period=max_period,tail_checks=tail_checks,cutoff_checks=cutoff_checks,known=known,known_alphabet_configurations=144),indent=2))
