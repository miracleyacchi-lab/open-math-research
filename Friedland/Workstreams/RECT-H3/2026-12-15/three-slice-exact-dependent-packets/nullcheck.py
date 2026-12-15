#!/usr/bin/env python3
"""Independent check in column nullspaces using NumPy int64 / GF(1009)."""
import numpy as np
from packets import packets
P=1009

def null(data):
    a=np.array(data,dtype=np.int64)%P
    m,n=a.shape
    piv=[]
    for col in range(n):
        j=len(piv)
        candidates=np.flatnonzero(a[j:,col])
        if not len(candidates): continue
        pick=j+candidates[-1]
        a[[pick,j]]=a[[j,pick]]
        a[j]=a[j]*pow(int(a[j,col]),P-2,P)%P
        v=a[:,col].copy()
        v[j]=0
        a=(a-v[:,None]*a[j])%P
        piv.append(col)
    free=[i for i in range(n) if i not in piv]
    out=np.zeros((n,len(free)),dtype=np.int64)
    out[free]=np.eye(len(free),dtype=np.int64)
    out[piv]=-a[:len(piv),free]%P
    assert not np.any(np.array(data,dtype=np.int64)@out%P)
    return out

def verify(a,k,b,m,v):
    seed=20261215+int((a,k,b,m,v)==(6,6,0,0,3))
    def draw(n):
        nonlocal seed
        arr=[]
        for i in range(n):
            seed=(1664525*seed+1013904223)&0xffffffff
            arr.append(seed%P)
        return np.array(arr,dtype=np.int64)
    X=np.array([draw(a) for _ in range(k)])
    Z=np.array([draw(3) for _ in range(k+b-m)])
    width=b+v
    U=[]
    for j in range(width):
        rows=list((X[:,:,None]*Z[:k,None,:]).reshape(k,3*a))
        if j<b:rows.extend(np.kron(np.eye(a,dtype=np.int64),Z[j if j<m else k+j-m]))
        if j<m:rows.extend(np.kron(X[j],np.eye(3,dtype=np.int64)))
        V=null(rows)
        assert V.shape[1]==3*a-k-a*int(j<b)-int(j<m)
        U.append(V)
    r=sum(u.shape[1] for u in U)
    blocks=[]
    for _ in range((r+2)//3):
        x,y=draw(a),draw(width)
        mtx=np.kron(x,np.eye(3,dtype=np.int64))
        blocks.append(np.hstack([y[j]*(mtx@V)%P for j,V in enumerate(U)]))
    if r:
        mat=np.vstack(blocks)
        assert null(mat).shape[1]==0
        if r%3: assert null(mat[:-3].T).shape[1]==0
    return r

if __name__=='__main__':
    ranks=[verify(*t) for t in packets()]
    print(len(ranks),'packets; largest residual',max(ranks))
    assert len(ranks)==155
