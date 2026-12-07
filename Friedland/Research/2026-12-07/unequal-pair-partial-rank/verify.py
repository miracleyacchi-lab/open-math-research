import numpy as np

def rank(A,p):
    A=np.array(A,dtype=np.int64).copy()%p
    if A.ndim!=2: raise ValueError(A.shape)
    r=0
    for j in range(A.shape[1]):
        if r==A.shape[0]: break
        ix=np.flatnonzero(A[r:,j])
        if not ix.size: continue
        k=r+int(ix[0]); A[[k,r]]=A[[r,k]]
        A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,p)%p
        A[r+1:,j:]=(A[r+1:,j:]-A[r+1:,j,None]*A[r,j:])%p
        r+=1
    return r
