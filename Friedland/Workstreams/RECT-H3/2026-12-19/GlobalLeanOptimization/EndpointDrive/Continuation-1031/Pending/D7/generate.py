#!/usr/bin/env python3
"""Literal AxisGraph colour chart for D7 (13,36,360;414).
This generates exact candidate matrices and inverse receipts over F101.
Formal readback and verification are separate.  No D9 accepted files are touched.
"""
from itertools import accumulate
from math import factorial
from json import dumps

B, A, G, D = 36, 10, 8, 3
P = 101
m = [3,2,2,2,2,2,5,5]
s = [6]*6+[5,5]
x = [0,2,2,2,2,2,0,0]
r = [s[i]-x[i]-m[i] for i in range(G)]
assert sum(m)==23 and sum(s)==B+A and sum(x)==A and all(z>=0 for z in r)
def word(v): return [i for i,k in enumerate(v) for _ in range(k)]
colours=word(m)+word(r)+word(x)
assert colours[:sum(m)]==word(m) and len(colours)==B+A
assert [colours.count(i) for i in range(G)]==s
L=B+(B-G)+A*(B-1)
assert L==414 and 18*D==414-360 and 18*(sum(m)-D)==360
scale=factorial(B+A)

def solve(A,n):
    # Deterministic elimination on a rectangular matrix; remember pivot rows.
    M=[row[:] for row in A]; ix=list(range(len(M)))
    for j in range(n):
        k=next((k for k in range(j,len(M)) if M[k][j]),None)
        if k is None: return None
        M[j],M[k]=M[k],M[j]; ix[j],ix[k]=ix[k],ix[j]
        u=pow(M[j][j],-1,P)
        M[j]=[v*u%P for v in M[j]]
        for k in range(j+1,len(M)):
            v=M[k][j]
            M[k]=[(a-v*b)%P for a,b in zip(M[k],M[j])]
    return ix[:n]

def inv(A):
    n=len(A)
    M=[a[:]+[int(i==j) for j in range(n)] for i,a in enumerate(A)]
    for j in range(n):
        k=next(k for k in range(j,n) if M[k][j]); M[j],M[k]=M[k],M[j]
        M[j]=[(a*pow(M[j][j],-1,P))%P for a in M[j]]
        for k in range(n):
            if k==j: continue
            u=M[k][j]; M[k]=[(a-u*b)%P for a,b in zip(M[k],M[j])]
    Q=[r[n:] for r in M]
    assert all(sum(A[i][k]*Q[k][j] for k in range(n))%P==int(i==j)
               for i in range(n) for j in range(n))
    return Q

def get_chart(seed):
    state=seed
    def val():
        nonlocal state
        state=(1664525*state+1013904223)&0xffffffff
        return 1+state%100
    W=[[val() for i in range(20)] for d in range(D)]
    ms=[]
    for g in range(G):
        outside=[i for i in range(sum(m)) if colours[i]!=g]
        slots=[j for j,p in enumerate(colours) if p==g]
        n=len(outside)
        raw=[]
        for d in range(D):
            for j in [None]+slots:
                row=[]
                for i in outside:
                    u=int(i==d) if i<D else W[d][i-D]
                    if j is None: z=scale
                    else:
                        assert (i!=j) and scale%(i-j)==0
                        z=(g-colours[i])*(scale//(i-j))
                    row.append(u*z)
                raw.append(row)
        mat=[[z%P for z in row] for row in raw]
        rows=solve(mat,n)
        if rows is None: return None
        part=[mat[i] for i in rows]
        ms.append(dict(colour=g,slots=slots,outside=outside,selectedRows=rows,
            rawDimensions=[len(raw),n],minorResidues=part,inverse=inv(part)))
    return dict(shape=[13,36,360,414],seed=seed, mod=P, scale=scale, labelCount=L,
                colourOfLabels=colours,ownerCoeffs=W, colours=ms)

if __name__=='__main__':
    for seed in range(20261221,20262221):
        q=get_chart(seed)
        if q is not None:
            print(dumps(q,separators=(',',':')))
            break
    else: raise RuntimeError('no candidate in deterministic seed range')
