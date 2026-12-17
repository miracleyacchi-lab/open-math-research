#!/usr/bin/env python3
"""Exact prime-field regression for the Kahn rank-one block exclusion.
Not a proof over all fields; the associated note contains that proof.
"""
from itertools import combinations, product
from random import Random
from functools import lru_cache

@lru_cache(None)
def exps(t,d):
    return tuple(e for e in product(range(3), repeat=t) if sum(e)==d)

def mul_linear(poly, v, p):
    out={}
    for e,c in poly.items():
        for i,a in enumerate(v):
            if a and e[i]<2:
                f=e[:i]+(e[i]+1,)+e[i+1:]
                out[f]=(out.get(f,0)+c*a)%p
    return {e:c for e,c in out.items() if c}

def polynomial(forms,t,p):
    f={(0,)*t:1}
    for v in forms: f=mul_linear(f,v,p)
    return f

def insert(basis,row,p):
    row=[x%p for x in row]
    for j,v in sorted(basis.items()):
        if row[j]:
            a=row[j];row=[(x-a*y)%p for x,y in zip(row,v)]
    j=next((i for i,a in enumerate(row) if a),None)
    if j is None:return False
    a=pow(row[j],-1,p);basis[j]=[a*x%p for x in row];return True

def independent(rows,p):
    b={}
    return all(insert(b,v,p) for v in rows)

def check(U,p,z=None):
    r=len(U);t=r+1
    if z is None:z=(1,)*t
    assert independent([z,*U],p)
    # All monomials of total local degree r+j, obtained by replacing
    # a nonempty subset of the U factors by z, span the possible
    # cancellation terms from later Q coefficients in the proof.
    for j in range(3):
        E=exps(t,r+j);B={}
        for ell in range(1,r+1):
            for omitted in combinations(range(r),ell):
                f=polynomial([z]*(j+ell)+[u for i,u in enumerate(U) if i not in omitted],t,p)
                insert(B,[f.get(e,0) for e in E],p)
        f=polynomial([z]*j+list(U),t,p)
        assert insert(B,[f.get(e,0) for e in E],p),(p,U,j)
    return 3

def projective_vectors(t,p):
    for i in range(t):
        for tail in product(range(p),repeat=t-i-1):yield (0,)*i+(1,)+tail

if __name__=='__main__':
    rng=Random(20261217)
    total=0
    for t in (2,3):
        for q in range(1,t+1):
            z=(1,)*q+(0,)*(t-q);count=0
            for U in combinations(projective_vectors(t,5),t-1):
                if independent([z,*U],5):count+=check(U,5,z)
            total+=count;print('F5 exhaustive projective bases t=',t,'support=',q,'checks=',count,flush=True)
    for p in (5,7,11):
        for t in (2,3,4):
            for q in range(1,t+1):
                z=(1,)*q+(0,)*(t-q);count=0
                for _ in range(250):
                    while True:
                        U=[tuple(rng.randrange(p) for _ in range(t)) for _ in range(t-1)]
                        if independent([z,*U],p):break
                    count+=check(U,p,z)
                total+=count;print('random p=',p,'t=',t,'support=',q,'checks=',count,flush=True)
        H=((1,1,0,0),(1,0,1,0),(0,1,1,0));count=0
        for a in product(range(p),repeat=3):
            U=[tuple((x+c)%p for x in h) for h,c in zip(H,a)]
            count+=check(U,p)
        total+=count;print('all exceptional lifts p=',p,'checks=',count,flush=True)
    print('TOTAL',total,'PASS',flush=True)
