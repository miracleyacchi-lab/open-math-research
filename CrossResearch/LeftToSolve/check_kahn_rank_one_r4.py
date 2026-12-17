#!/usr/bin/env python3
"""Exact modular tests for the local four-row span obstruction. Not a proof over all fields."""
from random import Random
from itertools import product
from collections import defaultdict

def rank(rows,p):
    B={}
    for row in rows:
        row=list(row)
        for k,b in sorted(B.items()):
            if row[k]: row=[(a-row[k]*c)%p for a,c in zip(row,b)]
        k=next((k for k,a in enumerate(row) if a),None)
        if k is not None: B[k]=[a*pow(row[k],-1,p)%p for a in row]
    return len(B)

def times(f,l,p):
    g=defaultdict(int)
    for e,a in f.items():
        for i,b in enumerate(l):
            if b and e[i]<2:
                u=e[:i]+(e[i]+1,)+e[i+1:]
                g[u]=(g[u]+a*b)%p
    return {e:a for e,a in g.items() if a}

def check(z,U,p):
    f={(0,)*5:1}; fs=[]
    for mask in range(16):
        g=f
        for i in range(4): g=times(g,z if mask>>i&1 else U[i],p)
        fs.append(g)
    for j in range(3):
        E=sorted(set().union(*(set(g) for g in fs)))
        M=[[g.get(e,0) for e in E] for g in fs]
        if rank(M,p)!=rank(M[1:],p)+1: return j
        fs=[times(g,z,p) for g in fs]
    return None

if __name__=='__main__':
    rng=Random(20261217)
    for p in (5,7,11):
        for q in range(1,6):
            z=[int(i<q) for i in range(5)]; n=0
            for _ in range(100):
                while True:
                    U=[[rng.randrange(p) for _ in range(5)] for _ in range(4)]
                    if rank([z]+U,p)==5:break
                bad=check(z,U,p)
                assert bad is None,(p,q,bad,z,U)
                n+=3
            print(p,q,n,'PASS',flush=True)
