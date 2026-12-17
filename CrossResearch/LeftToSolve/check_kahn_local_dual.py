#!/usr/bin/env python3
"""Exact modular regression for local dual-support lemmas, not an all-field proof."""
from itertools import product, combinations
from math import comb
from random import Random


def exps(n,d):
    return [e for e in product(range(3), repeat=n) if sum(e)==d]


def mul(f,l,p):
    g={}
    for e,c in f.items():
        for i,a in enumerate(l):
            if a and e[i]<2:
                u=e[:i]+(e[i]+1,)+e[i+1:]
                g[u]=(g.get(u,0)+c*a)%p
    return {e:c for e,c in g.items() if c}


def add(f,g,p,scale=1):
    h=f.copy()
    for e,c in g.items(): h[e]=(h.get(e,0)+scale*c)%p
    return {e:c for e,c in h.items() if c}


def power(f,l,k,p):
    for _ in range(k): f=mul(f,l,p)
    return f


def rank(rows,p):
    B={}
    for r in rows:
        r=[a%p for a in r]
        for j,b in sorted(B.items()):
            if r[j]: r=[(a-r[j]*c)%p for a,c in zip(r,b)]
        j=next((j for j,a in enumerate(r) if a),None)
        if j is not None: B[j]=[a*pow(r[j],-1,p)%p for a in r]
    return len(B)


def compositions(n,d):
    if n==0:
        if d==0: yield ()
    else:
        for i in range(d+1):
            for e in compositions(n-1,d-i):yield (i,)+e


def t_basis(t,d,p):
    W=[[int(j==i)-int(j==t-1) for j in range(t)] for i in range(t-1)]
    fs=[]
    for e in compositions(t-1,d):
        f={(0,)*t:1}
        for l,k in zip(W,e):f=power(f,l,k,p)
        fs.append(f)
    return fs


def rows(fs,E): return [[f.get(e,0) for e in E] for f in fs]


def check_local():
    count=0
    for p in (5,7,11):
        for t in range(1,7):
            for d in range(4):
                F=t_basis(t,d,p); G=t_basis(t,d+1,p)
                E=exps(t,d); E1=exps(t,d+1)
                L=[1]+[0]*(t-1)
                B=rows(G,E1)
                dim=rank(rows(F,E),p)+rank(B,p)-rank(B+rows([mul(f,L,p) for f in F],E1),p)
                assert dim==(0 if d<3 else comb(t,2)),(p,t,d,dim)
                if d==3:
                    P=[power({(0,)*t:1},[int(k==i)-int(k==j) for k in range(t)],3,p) for i,j in combinations(range(t),2)]
                    assert rank(rows(P,E),p)==dim
                    assert rank(B+rows([mul(f,L,p) for f in P],E1),p)==rank(B,p)
                count+=1
    print('local quotient kernels',count,'PASS')


def check_boundary():
    rng=Random(20261217); count=0
    for p in (5,7):
        n=p+3
        for _ in range(8):
            while True:
                local=[rng.randrange(p) for _ in range(3)]
                if sum(local)%p:break
            L=local+[1]*p; C=[0]*3+[1]*p; LT=local+[0]*p
            g={}
            for i,j in combinations(range(3),2):
                D=[int(k==i)-int(k==j) for k in range(n)]
                g=add(g,power({(0,)*n:1},D,3,p),p,rng.randrange(1,p))
            Q=power(g,L,p-1,p)
            assert Q and not mul(Q,L,p)
            for j in range(4):
                expected=power(power(g,LT,j,p),C,p-1-j,p)
                if j%2: expected={e:(-a)%p for e,a in expected.items()}
                actual={e:a for e,a in Q.items() if sum(e[:3])==3+j}
                assert actual==expected
            assert all(sum(e[:3])>=3 for e in Q)
            assert all(any(e[i]==0 for e in Q) for i in range(3))
            count+=1
    print('p+3 boundary reconstruction',count,'PASS')


def check_obstruction():
    p=7; A=[[0,1,6],[1,2,2],[1,4,4]]
    assert rank(A,p)==3
    Q={(0,0,0):1}
    for l in A:Q=mul(Q,l,p)
    assert Q and not mul(Q,[1,1,1],p)
    print('independent basis with nonzero annihilator, F7 PASS')

if __name__=='__main__':
    check_local();check_boundary();check_obstruction()
