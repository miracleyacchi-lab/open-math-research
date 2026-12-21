#!/usr/bin/env python3
"""Reproduce the deterministic D9 certificate. No check is a Lean substitute."""
from math import factorial
from json import dumps
P=101
D=factorial(50)
seed=20261221
state=seed
def entry():
    global state
    state=(1664525*state+1013904223)&0xFFFFFFFF
    return 1+state%100
W=[[entry() for _ in range(17)] for _ in range(3)]
def mat(g):
    outside=[a for a in range(20) if a%10 != g]
    out=[]
    for k in range(18):
        d,j=divmod(k,6)
        out.append([])
        for i in outside:
            u=int(i==d) if i<3 else W[d][i-3]
            if j==0:
                scale=D
            else:
                den=i-(g+10*(j-1))
                assert den and D%den==0
                scale=(g-i%10)*(D//den)
            out[-1].append(u*scale%P)
    return out
def invert(A):
    r=len(A)
    B=[a[:]+[int(i==j) for j in range(r)] for i,a in enumerate(A)]
    for i in range(r):
        k=next(k for k in range(i,r) if B[k][i])
        B[i],B[k]=B[k],B[i]
        p=pow(B[i][i],-1,P)
        B[i]=[x*p%P for x in B[i]]
        for j in range(r):
            if i!=j:
                c=B[j][i]
                B[j]=[(a-c*b)%P for a,b in zip(B[j],B[i])]
    inv=[row[r:] for row in B]
    assert all(sum(A[i][k]*inv[k][j] for k in range(r))%P==int(i==j)
               for i in range(r) for j in range(r))
    return inv
print(dumps(dict(seed=seed,prime=P,scale=D,ownerCoeffs=W,inverseData=[invert(mat(g)) for g in range(10)]),
    separators=(',',':')))
