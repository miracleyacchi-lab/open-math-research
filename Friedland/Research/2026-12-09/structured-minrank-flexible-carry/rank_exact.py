"""Exact modular elimination, copied from prior row-collision verifier.
Floating GEMM uses integer-valued dot products bounded by 2**53.
"""
import hashlib
import numpy as np
def vectors(tag,n,d):
    return np.array([[int.from_bytes(hashlib.sha256(f'{tag}/{i}/{j}'.encode()).digest()[:4],'big')%10007 for j in range(d)] for i in range(n)],dtype=np.int64)

def echelon(A,p,block=32):
    # Block elimination: apply swaps and elimination to the panel, and to the
    # right side of the pivot rows; delay lower trailing update until panel end.
    M=np.array(A,dtype=np.int64,copy=True)%p
    nr,nc=M.shape; assert min(nr,nc)*p*p < 2**53
    row=0;piv=[]
    for start in range(0,nc,block):
        end=min(start+block,nc); base=row
        if row==nr: break
        # trailing block is unchanged for unprocessed rows; coefficients
        # of previous panel pivot rows follow swaps.
        C=np.zeros((nr,end-start),dtype=np.int64)
        for j in range(start,end):
            inds=np.flatnonzero(M[row:,j])
            if not len(inds): continue
            k=row+int(inds[0]); M[[row,k]]=M[[k,row]];C[[row,k]]=C[[k,row]]
            t=row-base
            if t and end<nc:
                v=C[row,:t].astype(np.float64)@M[base:row,end:].astype(np.float64)
                M[row,end:]=(M[row,end:]-v.astype(np.int64))%p
            M[row,j:]=M[row,j:]*pow(int(M[row,j]),-1,p)%p
            if row+1<nr:
                f=M[row+1:,j].copy(); C[row+1:,t]=f
                M[row+1:,j:end]=(M[row+1:,j:end]-f[:,None]*M[row,j:end])%p
            piv.append(j);row+=1
            if row==nr: break
        t=row-base
        if t and row<nr and end<nc:
            v=C[row:,:t].astype(np.float64)@M[base:row,end:].astype(np.float64)
            M[row:,end:]=(M[row:,end:]-v.astype(np.int64))%p
    return M[:row],piv

def kernel(A,p):
    E,pc=echelon(A,p);d=A.shape[1];free=sorted(set(range(d))-set(pc));K=np.zeros((d,len(free)),dtype=np.int64)
    K[free,np.arange(len(free))]=1
    for i,j in reversed(list(enumerate(pc))): K[j]=-(E[i,j+1:]@K[j+1:])%p
    assert not np.any((A@K)%p)
    return K,len(pc)

def simple_rank(A,p):
    A=A.copy()%p;h=0
    for j in range(A.shape[1]):
        nz=np.flatnonzero(A[h:,j])
        if not len(nz):continue
        k=h+int(nz[0]);A[[h,k]]=A[[k,h]];A[h,j:]=A[h,j:]*pow(int(A[h,j]),-1,p)%p
        A[h+1:,j:]=(A[h+1:,j:]-A[h+1:,j,None]*A[h,j:])%p;h+=1
        if h==len(A):break
    return h

