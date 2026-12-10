#!/usr/bin/env python3
"""Independent exact regression for net-supply bounds and log-capacity cuts.
Finite controls, not a proof of an open node. Log capacities are encoded by
positive fractions; addition/subtraction of logs is multiplication/division.
"""
from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
import json, random

COUNT = Counter()

def factor(n):
    r=Counter(); p=2
    while p*p<=n:
        while n%p==0:
            r[p]+=1; n//=p
        p=3 if p==2 else p+2
    if n>1:r[n]+=1
    return r

def subsets(xs):
    return [frozenset(s) for k in range(len(xs)+1) for s in combinations(xs,k)]

def abundance(xs):
    return prod((F(x+1,x) for x in xs),start=F(1))

def pow_ge(b,e,z):
    if z<=1:return True
    if b<=1:return False
    if (b.bit_length()-1)*e>=z.bit_length():return True
    return b**e>=z

def check_rational(xs,D):
    if not xs:return
    xs=sorted(xs); m=len(xs); T=abundance(xs)
    assert T.denominator==D and D>=3 and D%2 and 1<T<2
    H=sum(factor(x+1)[2] for x in xs)
    assert T.numerator%(2**H)==0 and 2**H<2*D and 2**(m-1)<D
    assert 2*m<=D**2
    R=1; P=F(1)
    for i,x in enumerate(xs):
        gap=T-P
        assert F(1,D*R)<=gap<F(2*(m-i),x)
        assert x<2*(m-i)*D*R
        if i==m-1:
            assert pow_ge(2*m*D,2**(m-1)-1,R)
        R*=x; P*=F(x+1,x)
        COUNT['ordered_prefixes']+=1
    assert P==T
    assert pow_ge(D,3*D,xs[-1]+1)
    assert pow_ge(D,6*D,R+1)
    COUNT['component_and_product_bounds']+=1

def maxflow(nodes,cap,s,t):
    # Edmonds-Karp implemented independently in the multiplicative domain.
    r={(u,v):F(cap(u,v)) for u in nodes for v in nodes}
    total=F(1)
    while True:
        par={s:None}; queue=deque([s])
        while queue and t not in par:
            u=queue.popleft()
            for v in nodes:
                if v not in par and r[u,v]>1:
                    par[v]=u;queue.append(v)
        if t not in par:return total
        path=[];v=t
        while v!=s:
            u=par[v];path.append((u,v));v=u
        d=min(r[e] for e in path)
        assert d>1
        for u,v in path:
            r[u,v]/=d;r[v,u]*=d
            assert r[u,v]>=1
        total*=d
        COUNT['exact_augmentations']+=1

CASES=[{2:1,3:1},{2:2,3:1,5:1},{2:1,3:2,5:1},
       {2:6,3:1,5:1,7:1,13:1},
       {2:18,3:1,5:4,7:1,11:1,13:1,19:1,37:1,79:1,109:1,157:1,313:1}]

def actual(es):
    ps=sorted(es);odd=ps[1:];x={p:p**e for p,e in es.items()}
    fs={p:factor(x[p]+1) for p in ps}
    assert prod(x[p]+1 for p in ps)==2*prod(x.values())
    for q in ps:
        assert sum(fs[p][q] for p in ps)==es[q]+(q==2)
        COUNT['valuation_rows']+=1
    incoming={q:[p for p in ps if fs[p][q]] for q in odd}
    split={q for q in odd if len(incoming[q])>=2}
    cuts={U:prod(q**sum(fs[p][q] for p in ps if p not in U) for q in U) for U in subsets(odd)}
    for U,D in cuts.items():
        if not U:continue
        assert D==abundance(x[q] for q in U).denominator
        check_rational([x[q] for q in U],D);COUNT['actual_odd_cuts']+=1
        for C in (U,set(odd),U|{q for q in odd if q%3==1}):
            ext=prod(q**sum(fs[p][q] for p in ps if p not in C) for q in U)
            rec=prod(q**sum(fs[p][q] for p in C if p not in U) for q in U)
            assert ext*rec==D;COUNT['finite_deficit_splits']+=1
    def full(p,q):return q**fs[p][q] if q!=2 and p!=q else 1
    minimum={q:min(D for U,D in cuts.items() if q in U) for q in odd}
    for q in odd:
        assert maxflow(ps,full,2,q)==minimum[q]
        COUNT['full_single_sink_flows']+=1
    extra=[q for q in odd if q not in split][:3]
    profiles={frozenset({2}|split|set(S)) for S in subsets(extra)}
    if 5 in es and all(e==1 for p,e in es.items() if p not in (2,5)):
        profiles.add(frozenset({2,5}))
    for hubs in sorted(profiles,key=lambda S:(len(S),tuple(sorted(S)))):
        hodd=sorted(hubs-{2});par={}
        for q in odd:
            if q in hubs:continue
            assert len(incoming[q])==1
            p=incoming[q][0];assert fs[p][q]==es[q]
            # Binary is a terminating hub: no odd-parent size assertion here.
            if p!=2:assert x[p]>=2*x[q]-1
            elif x[p]<x[q]:COUNT['binary_size_exceptions']+=1
            par[q]=p
        def root(v):
            while v not in hubs:v=par[v]
            return v
        blocks={p:{q for q in ps if root(q)==p} for p in hubs}
        W={(q,p):sum(fs[v][q] for v in blocks[p]) for q in hodd for p in hubs}
        for p in hodd:
            d=es[p]-W[p,p];T=abundance(x[q] for q in blocks[p])
            H=sum(fs[q][2] for q in blocks[p])
            assert d>=1 and T.denominator==p**d
            assert T==F(2**H*prod(q**W[q,p] for q in hodd if q!=p),p**d)
            assert es[p]<3*d*p**d
            COUNT['net_exponent_bounds']+=1
        for q in par:
            T=set()
            for v in par:
                w=v
                while w not in hubs:
                    if w==q:T.add(v);break
                    w=par[w]
            out=prod(p**sum(fs[v][p] for v in T) for p in hodd)
            H=sum(fs[v][2] for v in T)
            assert abundance(x[v] for v in T)==F(2**H*out,x[q]) and out<x[q]
            COUNT['route_bounds']+=1
        hc={J:prod(q**sum(W[q,p] for p in hubs if p not in J) for q in J) for J in subsets(hodd)}
        for J,D in hc.items():
            assert cuts[frozenset(q for q in odd if root(q) in J)]==D
            for U,D1 in cuts.items():
                if U&hubs==J:
                    assert D1>=D;COUNT['compression_cuts']+=1
        def compressed(p,q):return q**W[q,p] if q!=2 and q!=p else 1
        for q in hodd:
            D=min(d for J,d in hc.items() if q in J)
            assert D==minimum[q]==maxflow(sorted(hubs),compressed,2,q)
            COUNT['compressed_single_sink_flows']+=1
        for J in subsets(hodd):
            demand={q:q if q in J else 1 for q in hodd};total=prod(demand.values())
            sink=-1
            def augmented(p,q):
                if q==sink:return demand.get(p,1)
                if p==sink:return 1
                return compressed(p,q)
            possible=all(D>=prod(demand[q] for q in K) for K,D in hc.items())
            assert (maxflow(sorted(hubs)+[sink],augmented,2,sink)==total)==possible
            COUNT['multi_sink_flows']+=1
        if hubs=={2,5}:
            D5=5**W[5,2]
            for q in odd:
                expected=D5 if q==5 else x[q] if root(q)==2 else min(x[q],D5)
                assert minimum[q]==expected
                COUNT['single_five_geometry']+=1
        COUNT['block_profiles']+=1
    COUNT['known_UPNs']+=1

def main():
    for es in CASES:actual(es)
    rng=random.Random(1052)
    for _ in range(1000):
        xs=[2*rng.randrange(1,151)+1 for i in range(rng.randint(1,7))]
        T=abundance(xs)
        if T<2:
            check_rational(xs,T.denominator);COUNT['relaxed_products']+=1
    print(json.dumps(COUNT,sort_keys=True))
    print('PASS: exact rational and finite network controls; no proof of an open node.')
if __name__=='__main__':main()
