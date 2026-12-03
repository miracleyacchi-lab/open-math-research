"""Exact modular checks for two-stage Fourier remainder theorem."""
import itertools, argparse
import numpy as np

def rr(M,p):
    A=np.array(M,dtype=np.int64,copy=True)%p; row=0; piv=[]
    for j in range(A.shape[1]):
        cand=np.flatnonzero(A[row:,j]);
        if not len(cand): continue
        i=row+int(cand[0]); A[[row,i]]=A[[i,row]];A[row]=A[row]*pow(int(A[row,j]),-1,p)%p
        ids=np.flatnonzero(A[:,j]);ids=ids[ids!=row];A[ids]=(A[ids]-A[ids,j,None]*A[row])%p
        piv.append(j);row+=1
        if row==A.shape[0]:break
    return A,piv

def rank(M,p):return len(rr(M,p)[1])
def kernel(M,p):
    R,P=rr(M,p);F=[i for i in range(R.shape[1]) if i not in P];K=np.zeros((R.shape[1],len(F)),np.int64)
    K[F,np.arange(len(F))]=1
    if P:K[P,:]=-R[:len(P),F]%p
    return K

def etas(b,L,p):
    result=[]
    for l in range(1,L+1):
        u=np.array([pow(j,l,p) for j in range(b)],np.int64);v=(b*u-u.sum())%p;eta=np.cumsum(v)%p
        assert np.array_equal((eta-np.roll(eta,1))%p,v);result.append(eta)
    return result

def projections(h,k,p):
    q=k-1;L,d=divmod(h-1,q);d+=1
    I=np.eye(h,dtype=np.int64);D=I-np.roll(I,1,axis=0)
    V=[D[:,:q]-np.roll(D[:,:q],i*q,axis=0) for i in range(1,L+1)]
    P0=np.zeros((d,h),np.int64);P0[(np.arange(h)%q)%d,np.arange(h)]=1
    # The unique sum-zero coefficient vector alpha with D alpha=W is
    # prefix(W) minus its mean, when W has sum zero.
    P=P0@(I-pow(h,-1,p)*np.ones((h,h),np.int64))@np.tril(np.ones((h,h),np.int64))%p
    VV=np.concatenate(V,axis=1)
    assert rank(VV,p)==h-d and not np.any(P@VV%p)
    # Exact quotient identity for W supported on active 0..k-1 with sum zero.
    W=I[:,:q]-I[:,q:q+1]
    E=np.zeros((d,k),np.int64);E[(np.arange(k)-1)%d,np.arange(k)]=1
    assert not np.any((P@(W-np.roll(W,-1,axis=0))+E@W[:k])%p)
    return V,P

