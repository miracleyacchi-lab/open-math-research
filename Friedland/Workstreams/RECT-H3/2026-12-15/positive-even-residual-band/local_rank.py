"""Actual projected radial and crossed product rows, not a full tangent test."""
import numpy as np
from check import route,sizes
def rank(A,P):
    A=np.array(A,dtype=np.int64,copy=True)%P;r=0
    for j in range(A.shape[1]):
        ix=np.flatnonzero(A[r:,j])
        if not len(ix):continue
        i=r+int(ix[0]);A[[r,i]]=A[[i,r]]
        A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,P)%P
        if r+1<len(A):A[r+1:,j:]=(A[r+1:,j:]-A[r+1:,j,None]*A[r,None,j:])%P
        r+=1
        if r==A.shape[0]:break
    return r
a,b,c,t,d=38,47,50,16,26
L,R,E=sizes(a,b,c);ts,asg=route(a,b,c,t,d,full=True,certificate=True)
offset=np.cumsum([0]+ts).tolist()
for target in (9,8):
    s=ts[target];A=a-s;B=b-s;P=1009
    rng=np.random.default_rng(20261215+target)
    x=rng.integers(0,P,(R,A),dtype=np.int64);y=rng.integers(0,P,(R,B),dtype=np.int64)
    # Outside selected owner projected pairs are independently generic.
    rows=[np.outer(x[i],y[i]).ravel() for i in range(R) if not offset[target]<=i<offset[target+1]]
    for (j,w),targets in asg.items():
        if targets!=(target,):continue
        i=offset[j+1]-w-1
        for k in range(i+1,offset[j+1]):
            rows.extend([np.outer(x[i],y[k]).ravel(),np.outer(x[k],y[i]).ravel()])
    rk=rank(rows,P)
    assert rk==A*B==len(rows),(target,len(rows),rk,A*B)
    print('actual projected GF(1009) rows:',target,'owner size',s,'dimension',A*B,'rank',rk,flush=True)
