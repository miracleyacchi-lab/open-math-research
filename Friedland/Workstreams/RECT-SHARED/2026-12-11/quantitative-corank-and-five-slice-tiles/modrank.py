"""Small independent integer elimination for local template replay."""
import numpy as np
def rank(M,p):
    A=np.array(M,dtype=np.int64,copy=True)%p;k=0
    for j in range(A.shape[1]):
        if k==A.shape[0]:break
        ids=np.flatnonzero(A[k:,j])
        if not len(ids):continue
        i=int(ids[0])+k
        A[[k,i]]=A[[i,k]]
        A[k,j:]=A[k,j:]*pow(int(A[k,j]),-1,p)%p
        A[k+1:,j:]=(A[k+1:,j:]-A[k+1:,j,None]*A[k,j:])%p
        k+=1
    return k
