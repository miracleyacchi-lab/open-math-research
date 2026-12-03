#!/usr/bin/env python3
"""Independent standard-library verifier of 4x3x3 base tangent minor."""
from hashlib import sha256
from json import dumps

P=101
A=4;M=3
X=[[4,1,0,1],[2,4,2,0],[1,3,4,3],[4,0,4,0],[2,1,1,3]]
Y=[[1,2,1],[0,3,2],[3,3,4],[2,1,3],[4,4,4]]
Z=[[3,1,1],[0,0,1],[1,2,2],[3,4,4],[3,4,1]]

def entry(t,ix,iy,iz,dim,var):
    if var<A:return (1 if ix==var else 0)*Y[t][iy]*Z[t][iz]
    if var<A+M:return X[t][ix]*(1 if iy==var-A else 0)*Z[t][iz]
    return X[t][ix]*Y[t][iy]*(1 if iz==var-A-M else 0)

def matrix():
    return [[entry(t,i,j,k,A,var) % P for t in range(5) for var in range(A+2*M)]
            for i in range(A) for j in range(M) for k in range(M)]

def pivots_minor_mod(mat):
    U=[r[:] for r in mat]
    rows,cols=len(U),len(U[0]);pivots=[];row=0;d=1
    for c in range(cols):
        if row==rows:break
        rr=next((r for r in range(row,rows) if U[r][c]),None)
        if rr is None:continue
        if rr!=row:U[row],U[rr]=U[rr],U[row]; d=(-d)%P
        pv=U[row][c];d=d*pv%P
        inv=pow(pv,-1,P)
        for rr2 in range(row+1,rows):
            if not U[rr2][c]:continue
            scale=U[rr2][c]*inv%P
            for cc in range(c+1,cols):U[rr2][cc]=(U[rr2][cc]-scale*U[row][cc])%P
            U[rr2][c]=0
        pivots.append(c);row+=1
    return pivots,d

def det_minor(mat, cols):
    A=[[row[c] for c in cols] for row in mat];n=len(A);d=1
    for c in range(n):
        rr=next((r for r in range(c,n) if A[r][c]),None)
        if rr is None:return 0
        if rr!=c:A[c],A[rr]=A[rr],A[c];d=-d
        pivot=A[c][c]%P;d=d*pivot%P
        inv=pow(pivot,-1,P)
        for j in range(c+1,n):
            factor=A[j][c]*inv%P
            for k in range(c+1,n):A[j][k]=(A[j][k]-factor*A[c][k])%P
            A[j][c]=0
    return d%P

if __name__=='__main__':
    mat=matrix();cols,d=pivots_minor_mod(mat);det=det_minor(mat,cols)
    assert len(cols)==36 and d==det and det!=0
    h=sha256(dumps({'X':X,'Y':Y,'Z':Z},sort_keys=True,separators=(',',':')).encode()).hexdigest()
    print(dumps({'field':101,'format':[4,3,3],'points':5,'rows':36,'columns':50,'rank':len(cols),'selected_columns':cols,'nonzero_minor_mod_101':det,'witness_sha256':h,'status':'A4_BASE_FULL_RANK_CERTIFIED'},sort_keys=True))
