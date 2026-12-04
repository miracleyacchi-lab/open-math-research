"""Independent integer enumeration of the nine completed gap certificates.
All prime tests are exact via a sieve; a coverage violation raises an error.
"""
from fractions import Fraction as F
from math import isqrt,prod
from bisect import bisect_right
from collections import Counter,defaultdict
from pathlib import Path
import json

C=200000
spf=list(range(C+2))
for d in range(2,isqrt(C+1)+1):
    if spf[d]==d:
        for n in range(d*d,C+2,d):
            if spf[n]==n:spf[n]=d
primes=[p for p in range(3,C+1) if p!=5 and spf[p]==p]

def children(p):
    n=p+1;out=[]
    while n>1:
        q=spf[n];k=0
        while n%q==0:n//=q;k+=1
        if q in (2,5):continue
        if k!=1:return None
        out.append(q)
    return out

def score(P):
    down={p:children(p) for p in P};up={}
    for p,cs in down.items():
        assert cs is not None
        for q in cs:assert q in P and q not in up;up[q]=p
    factors=defaultdict(set)
    # Start separately at every actual edge, and every virtual leaf edge.
    for p in P:
        q=p;w=[]
        if not down[p]:
            w=[p+1];factors[1].add(tuple(w))
            while q in up:
                r=up[q];w.append((r+1)//q);q=r
                factors[len(w)].add(tuple(w))
        q=p;w=[]
        while q in up:
            r=up[q];w.append((r+1)//q);q=r
            factors[len(w)].add(tuple(w))
    return max([0]+[len(v)-n for n,v in factors.items()])

def check(K,T):
    c=Counter();delta=T-1;mx=0;maxcap=0
    stack=[(frozenset(),frozenset())]
    while stack:
        P,roots=stack.pop();c['nodes']+=1
        f=prod(F(p+1,p) for p in P);gap=T-f;assert gap>0
        delta=min(delta,gap/2);cap=1+int(4*(K+1)*T/gap)
        assert cap<=C;maxcap=max(maxcap,cap)
        for p in primes[bisect_right(primes,max(P,default=2)):bisect_right(primes,cap)]:
            cs=children(p)
            if cs is None or not set(cs)<=roots:continue
            g=f*F(p+1,p)
            if g>=T:c['above_target']+=1;continue
            Q=P|{p}
            if score(Q)>K:c['complexity_reject']+=1;continue
            mx=max(mx,p);stack.append((Q,(roots-set(cs))|{p}))
    return {'K':K,'target':str(T),'delta':str(delta),'largest_retained_label':mx,'max_derived_candidate_cap':maxcap,'counts':dict(c)}

ref=json.loads(Path(__file__).with_name('verification.json').read_text())
rows=[]
for r in ref['gap_examples']:
    assert r['status']=='CLOSED'
    q=check(r['K'],F(r['target']))
    for k in ('delta','largest_retained_label'):assert q[k]==r[k],(q,r)
    for k in ('nodes','above_target','complexity_reject'):assert q['counts'].get(k,0)==r['counts'].get(k,0),(q,r)
    rows.append(q)
print(json.dumps({'all_gap_examples_reproduced':True,'rows':rows},sort_keys=True,indent=2))
