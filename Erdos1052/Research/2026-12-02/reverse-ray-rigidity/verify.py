#!/usr/bin/env python3
"""Independent standard-library verification; no import of audit.py."""
import json
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path
F=Fraction
src=json.loads(Path(__file__).with_name('verification.json').read_text())

def isprime(n):
    if n<2:return False
    d=2
    while d*d<=n:
        if n%d==0:return False
        d+=1
    return True

def ordinary(n):
    out=[]
    for d in range(2,isqrt(n)+1):
        while n%d==0:
            if d not in (2,5):out.append(d)
            n//=d
        if d*d>n:break
    if n>1 and n not in (2,5):out.append(n)
    return out

def gap_check(row):
    # Direct integer-label enumeration, rather than generation from smooth products.
    B=row['B']; T=F(row['target']); small=[p for p in range(3,B+1) if p!=5 and isprime(p)]
    initial=[]
    for mask in range(1<<len(small)):
        S=tuple(p for i,p in enumerate(small) if mask>>i&1)
        children=[q for p in S for q in ordinary(p+1)]
        if len(children)!=len(set(children)) or not set(children)<=set(S):continue
        roots=frozenset(S)-set(children)
        value=F(prod(p+1 for p in S),prod(S))
        initial.append((S,roots,value,0))
    queue=[s for s in initial if s[2]<T]; nodes=edges=0
    min_gap=T; max_q=max_bound=max_depth=0
    for S,roots,value,last in queue:
        nodes+=1; g=T-value
        min_gap=min(min_gap,g)
        max_depth=max(max_depth,sum(p>B for p in S))
        bound=(g+4*value)//g
        max_bound=max(max_bound,bound)
        # An explicit resource stop is not a certificate.
        if bound>1000000 or nodes>200000:raise RuntimeError('OPEN')
        for p in range(max(B,last)+1,bound+1):
            if p==5 or not isprime(p):continue
            ch=ordinary(p+1); C=set(ch)
            if len(ch)!=len(C) or not C<=roots or (last and last not in C):continue
            v=value*F(p+1,p)
            if v>=T:continue
            edges+=1;max_q=max(max_q,p)
            queue.append((S+(p,),roots-C|{p},v,p))
    got=dict(initial=len(initial),nodes=nodes,edges=edges,max_q=max_q,max_bound=max_bound,max_depth=max_depth,min_gap=str(min_gap),gap_certificate=str(min_gap/2))
    assert all(row[k]==v for k,v in got.items()),(row,got)
    return nodes,edges

def graph_check():
    # Construct unique predecessor via repeated division; independently count cycles
    # by repeatedly deleting zero-indegree vertices in the reverse graph.
    # For each actual cycle check return to a composite residue modulo seven primes.
    total=edges=cycles=returns=0
    for D in range(1,src['graph']['limit']+1):
        if D%2==0 or D%5==0:continue
        states={r for r in range(1,D+1,2) if r%5 and gcd(r,D)==1}
        prev={};mult={};indeg={r:0 for r in states}
        for r in states:
            z=r+D
            while z%10==0:z//=10
            while z%5==0:z//=5
            while z%2==0:z//=2
            m=(r+D)//z
            if z in states and m%2==0:
                prev[r]=z;mult[r]=m;indeg[z]+=1
        queue=[r for r in states if not indeg[r]]
        for r in queue:
            if r in prev:
                s=prev[r];indeg[s]-=1
                if not indeg[s]:queue.append(s)
        remaining=set(states)-set(queue)
        c=0
        while remaining:
            r0=min(remaining);r=r0;word=[]
            while True:
                assert r in remaining
                remaining.remove(r);word.append(mult[r]);r=prev[r]
                if r==r0:break
            # Reverse traversal of predecessor map is reverse time.
            word=word[::-1];A=prod(word);B=0
            for m in word:B=m*B+1
            for p in (7,11,13,17,19,23,29):
                z=0
                for k in range(1,p+1):
                    z=(A*z-B)%p
                    if z==0:break
                assert z==0
                returns+=1
            c+=1
        total+=len(states);edges+=len(prev);cycles+=c
        if str(D) in src['graph']['examples']:
            assert src['graph']['examples'][str(D)]==dict(states=len(states),edges=len(prev),cycles=c)
    assert (total,edges,cycles)==tuple(src['graph'][k] for k in ('states','edges','cycles'))
    return dict(states=total,edges=edges,cycles=cycles,modular_returns=returns)

def cap_examples():
    results=[]
    for row in src['gap']:
        if row['target']!='2':continue
        d=F(row['gap_certificate']);a=1
        # e>=41 exact correction bound; at and beyond a no candidate can have F sufficiently small.
        while 2*(F(1,2**a)+F(1,5**41)+F(1,2**a*5**41))>=d:a+=1
        results.append({'B':row['B'],'a_upper_for_e_ge_41':a-1})
    return results

if __name__=='__main__':
    rows=[gap_check(r) for r in src['gap']]
    out=dict(graph=graph_check(),gap_rows=len(rows),prefix_nodes=sum(r[0] for r in rows),prefix_edges=sum(r[1] for r in rows),small_B_upper_bounds=cap_examples())
    print(json.dumps(out,indent=2))
