#!/usr/bin/env python3
"""Exact finite checks of annihilator dimensions and small-degree kernels."""
from itertools import product
from random import Random
from check_compound_and_mixed import rank, mul

def E(n,d):
    return [e for e in product(range(3),repeat=n) if sum(e)==d] if d>=0 else []

def matrix_columns(n,source,forms,p):
    cols=[]
    for e in source:
        f={(e):1}
        for a in forms:f=mul(f,a,p,2)
        cols.append(f)
    return cols

def stack_rank(n,src,form_lists,p):
    if not src:return 0
    rows=[]
    for forms in form_lists:
        tgt=E(n,sum(src[0])+len(forms))
        cols=matrix_columns(n,src,forms,p)
        rows += [[g.get(e,0) for g in cols] for e in tgt]
    return rank(rows,p)

def main():
    rng=Random(61217); cases=0
    for p in (2,3,5,7):
        for k,s in ((1,2),(2,2),(1,3),(2,3)):
            n=k+s
            for _ in range(3):
                L=[[rng.randrange(p) for j in range(s)] for i in range(k)]
                U=[[int(j==i) for j in range(k)]+[-a%p for a in L[i]] for i in range(k)]
                for d in range(2*n+1):
                    X=E(n,d);Y=E(s,d-2*k)
                    a=len(X)-stack_rank(n,X,[[u] for u in U],p)
                    b=len(Y)-stack_rank(s,Y,[[l]*3 for l in L],p)
                    assert a==b,(p,k,s,L,d,a,b)
                    cases+=1
    print('annihilator dimension identities',cases,'PASS',flush=True)
    cases=0
    for p in (5,7,11):
        for n in range(2,7):
            for s in range(1,n+1):
                for _ in range(6):
                    L=[rng.randrange(1,p) if j<s else 0 for j in range(n)]
                    src=E(n,1)
                    dim=n-stack_rank(n,src,[[L]*3],p)
                    assert dim==(n if s==1 else 1 if s==2 else 0),(p,n,L,dim)
                    cases+=1
    print('linear annihilator classifications',cases,'PASS',flush=True)
if __name__=='__main__':main()
