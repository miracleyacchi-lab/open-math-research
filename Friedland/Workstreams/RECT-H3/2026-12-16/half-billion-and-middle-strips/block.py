"""Exact integer blocked elimination. Float64 only transports integers
bounded by 256*(P-1)^2, far below 2**53. No numerical rank tolerance."""
import numpy as np
P=1009
def red(x):
    x -= P*np.floor(x/P)
    return x
def exact_rank_block(A,panel=48):
    assert 1<=panel<=256
    A=np.asarray(A,dtype=np.float64).copy()
    red(A)
    m,n=A.shape
    r=0
    for left in range(0,n,panel):
        right=min(n,left+panel)
        beg=r
        L=np.zeros((m-r,right-left),dtype=np.float64)
        for j in range(left,right):
            choices=np.flatnonzero(A[r:,j])
            if not choices.size: continue
            i=r+int(choices[0])
            if i!=r:
                A[[r,i],:]=A[[i,r],:]
                L[[r-beg,i-beg],:]=L[[i-beg,r-beg],:]
            inv=pow(int(A[r,j]),P-2,P)
            amount=r-beg
            if amount and right<n:
                A[r,right:]-=L[amount,:amount]@A[beg:r,right:]
            A[r,j:right] *= inv
            red(A[r,j:right])
            if right<n:
                # Reduce before multiplying by the inverse; bounded integers.
                red(A[r,right:])
                A[r,right:] *= inv
                red(A[r,right:])
            factors=A[r+1:,j].copy()
            L[amount+1:,amount]=factors
            if j+1<right:
                A[r+1:,j+1:right]-=factors[:,None]*A[r,j+1:right][None,:]
                red(A[r+1:,j+1:right])
            A[r+1:,j]=0
            r+=1
            if r==m: return r
        if right<n and r>beg:
            A[r:,right:]-=L[r-beg:,:r-beg]@A[beg:r,right:]
            red(A[r:,right:])
    return r
if __name__=="__main__":
    from actual_witnesses import echelon
    rng=np.random.Generator(np.random.PCG64(75004))
    for m,n,r in [(m,n,r) for m in [1,7,49,80] for n in [1,11,47,57,82] for r in [0,min(m,n)//2,min(m,n)]]:
        for z in [0,1,2]:
            A=(rng.integers(0,P,size=(m,r))@rng.integers(0,P,size=(r,n)))%P
            if z==1: A[:,::3]=0
            if z==2: A[::5,:]=0
            expect=len(echelon(A)[1])
            for b in [1,13,48,64]:
                assert expect==exact_rank_block(A,b),(m,n,r,z,b)
    print("720 exact comparisons: PASS")
