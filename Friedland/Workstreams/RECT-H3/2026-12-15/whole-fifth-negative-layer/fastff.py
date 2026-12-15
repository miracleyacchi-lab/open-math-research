"""Blocked exact integer elimination using float64 only for provably exact integer sums."""
import numpy as np
P=1009
def mod(A,p=P,out=None):
    # For integer A and |A| < 2^42 all nonintegral quotients have distance >= 1/p
    # from the nearest integer, far above the correctly rounded division error.
    Q=np.floor(np.divide(A,p))
    if out is None:return A-p*Q
    np.subtract(A,p*Q,out=out)
    return out
# Every GEMM in the algorithm is a sum of >=0 integer products with
# summands <=1008^2, and n*1008^2<2^53 for every checked matrix.
def kernel(A,block=32):
    W=np.array(A,dtype=np.float64,copy=True,order='C')
    mod(W,P,out=W)
    m,n=W.shape
    assert max(m,n)*(P-1)**2<2**42
    piv=[]; k=0
    for start in range(0,n,block):
        end=min(start+block,n)
        k0=k
        M=np.zeros((m,block), dtype=np.float64)
        for j in range(start,end):
            t=np.flatnonzero(W[k:,j])
            if not t.size:continue
            i=k+int(t[0])
            if i!=k:
                W[[i,k]]=W[[k,i]]
                M[[i,k]]=M[[k,i]]
            if k>k0 and end<n:
                W[k,end:]=mod(W[k,end:]-M[k,:k-k0]@W[k0:k,end:],P)
            inv=pow(int(W[k,j]),-1,P)
            W[k,j:]=mod(W[k,j:]*inv,P)
            if k+1<m:
                M[k+1:,k-k0]=W[k+1:,j]
                W[k+1:,j+1:end]=mod(W[k+1:,j+1:end]-W[k+1:,j,None]*W[k,j+1:end],P)
                W[k+1:,j]=0
            piv.append(j);k+=1
            if k==m:break
        if end<n and k>k0 and k<m:
            prod=M[k:,:k-k0]@W[k0:k,end:]
            W[k:,end:]=mod(W[k:,end:]-prod,P)
        if k==m:break
    free=np.setdiff1d(np.arange(n),piv)
    V=np.zeros((n,len(free)),dtype=np.float64)
    V[free]=np.eye(len(free))
    if len(free):
        for i,j in reversed(list(enumerate(piv))):
            V[j]=mod(-W[i,j+1:]@V[j+1:],P)
    return V.astype(np.int64)
