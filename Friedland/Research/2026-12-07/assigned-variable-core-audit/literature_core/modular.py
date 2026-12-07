"""Exact Gauss-Jordan operations for small prime-field audit matrices."""
import numpy as np

def rref(A,p):
    A=np.array(A,dtype=np.int64,copy=True)%p
    rows,cols=A.shape
    pivot_columns=[]
    row=0
    for col in range(cols):
        if row==rows:break
        nonzero=np.flatnonzero(A[row:,col])
        if not len(nonzero):continue
        pivot=row+int(nonzero[0])
        A[[row,pivot]]=A[[pivot,row]]
        A[row]=A[row]*pow(int(A[row,col]),-1,p)%p
        coeff=A[:,col].copy();coeff[row]=0
        A=(A-coeff[:,None]*A[row])%p
        pivot_columns.append(col);row+=1
    return A,pivot_columns

def rank(A,p):return len(rref(A,p)[1])

def null(A,p,n):
    A=np.asarray(A,dtype=np.int64).reshape(-1,n)
    R,pivots=rref(A,p)
    free=[i for i in range(n) if i not in set(pivots)]
    N=np.zeros((n,len(free)),dtype=np.int64)
    N[free,np.arange(len(free))]=1
    N[pivots,:]=-R[:len(pivots),free]%p
    assert not np.any(A@N%p)
    return N
