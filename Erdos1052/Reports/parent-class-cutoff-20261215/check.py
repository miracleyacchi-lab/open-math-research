"""Exact arithmetic stress controls, not a finite H2 proof."""
from random import Random
from collections import Counter
from fractions import Fraction as Q
from math import prod
from functools import lru_cache
import sympy as sp

rng=Random(1052)
counts=Counter()

def inspect(rows, roots, label):
    K0=len(rows)
    parent={v:u for u,(_,_,ch) in enumerate(rows) for v in ch}
    order=sorted((i for i in range(K0) if rows[i][1]),key=lambda i:(rows[i][1],rng.random()))
    K=len(order)
    Y=sum(h for h,w,ch in rows)
    d=Y-K
    weights=[rows[i][1] for i in order]
    S=[0]
    for w in weights:S.append(S[-1]+w)
    T=[s+d+j+5 for j,s in enumerate(S)]
    @lru_cache(None)
    def sub(v):
        return {v}.union(*(sub(c) for c in rows[v][2]))
    def rec(v,cut):
        if v in cut:return -1
        h,w,ch=rows[v]
        return 2**h*5**w*prod(rec(c,cut) for c in ch)-1
    def source(cut):
        return 2*prod(rec(v,cut) for v in roots)
    F=[source(set(order[j:])) for j in range(K+1)]
    for j,f in enumerate(F):
        assert f%2==0 and abs(f)<=2*3**(d+j)*5**S[j]
    eligible=all((F[j]-1)%5**weights[j]==0 for j in range(K))
    delta=[2*T[j]-T[j+1] for j in range(K)]
    eps=[Q(delta[j],T[j]) for j in range(K)]
    hidden=[]; Jlist=[]
    for j,v in enumerate(order):
        cut=set(order[j:]); prior=set(order[:j]); w=weights[j]
        u=parent.get(v); ancestors=[]; z=v
        while z in parent:z=parent[z];ancestors.append(z)
        D=sum(rows[i][1] for i in prior&(sub(v)-{v}))
        G=sum(rows[i][1] for i in prior&(sub(u) if u is not None else set(range(K0))))
        J=G-D;Jlist.append(J)
        hid=bool(set(ancestors)&cut);hidden.append(hid)
        if hid:
            assert F[j]==F[j+1]
            counts['hidden identities']+=1
        else:
            h,_,ch=rows[v]
            m=2**h*prod(rec(c,cut-{v}) for c in ch)
            beta=source(cut|{u}) if u is not None else 0
            assert F[j+1]==beta+(F[j]-beta)*(1-m*5**w)
            assert abs(m*(1-beta))<=3**(d+j+2)*5**(S[j]-J)
            counts['visible affine identities']+=1
            if (F[j]-1)%5**w==0:
                c=(F[j]-1)//5**w; L=c-m*(1-beta)
                assert L%2==1
                assert (F[j+1]-1)//5**w==L-m*c*5**w
                assert Q(abs(L))<Q(5)**(T[j]-2-min(w,J))
                counts['nonzero residual controls']+=1
        if j+1<K and (F[j]-1)%5**w==0 and (F[j+1]-1)%5**weights[j+1]==0:
            assert delta[j]+delta[j+1]>=min(Q(T[j],4),Q(J,2))
            if hid:assert eps[j]+eps[j+1]>=Q(1,8)
            counts['eligible two-step losses']+=1
    if not eligible:return
    counts['congruent forests '+label]+=1
    assert all(x>=4 for x in delta)
    assert all(0<x<1 for x in eps)
    last={}; gaps=[]; g=len({parent.get(v) for v in order})
    for j,v in enumerate(order):
        u=parent.get(v)
        if u in last and j+1<K:
            i=last[u]
            assert Jlist[j]>=weights[i]
            assert eps[i]+eps[j]+eps[j+1]>=Q(1,2**(j-i+3))
            gaps.append(j-i)
        last[u]=j
    n=len(gaps)
    assert n>=max(0,K-g-1)
    assert sum(gaps)<=g*K
    if n:
        val=sum(Q(1,2**gap) for gap in gaps)
        assert sum(eps)>=val/24
        assert (val/n)**n>=Q(1,2**(g*K))
        counts['nontrivial global losses']+=1
    assert T[-1]==(d+5)*2**K*prod(1-x/2 for x in eps)
    assert sum(hidden)<=16*sum(eps)+1
    true_roots=len(roots)
    assert true_roots<=2*d+7+40*sum(eps)

# Random row forests, including hidden positives, ties, and composite labels.
for _ in range(18000):
    N=rng.randrange(1,19); children=[[] for _ in range(N)];roots=[]
    for i in range(N):
        if i==0 or rng.randrange(4)==0:roots.append(i)
        else:children[rng.randrange(i)].append(i)
    rows=[(rng.randrange(1,5),rng.randrange(4),ch) for ch in children]
    inspect(rows,roots,'random')
# True source factorization controls with repeated ordinary factors expanded into copies.
# These are local identities, not claims of distinct-prime UPN solutions.
for E in range(1,23):
    rows=[]
    def add(p):
        f=sp.factorint(p+1); i=len(rows);rows.append(None)
        children=[add(int(q)) for q,k in f.items() if q not in (2,5) for _ in range(k)]
        rows[i]=(int(f.get(2,0)),int(f.get(5,0)),children)
        return i
    roots=[add(int(p)) for p,k in sp.factorint((5**E+1)//2).items() for _ in range(k)]
    if sum(w for h,w,ch in rows)<E:
        inspect(rows,roots,'factored source')
for k in sorted(counts):print(k,counts[k])
assert counts['nontrivial global losses'] and counts['eligible two-step losses']
print('PASS: exact arithmetic controls; no absolute bound or H2 closure certified')
