"""Exact finite-field linear algebra, from executed check.py."""
import numpy as np
def rref(A,p):
 A=np.array(A,dtype=np.int64)%p;m,n=A.shape;k=0; piv=[]
 for j in range(n):
  ii=np.flatnonzero(A[k:,j])
  if len(ii)==0:continue
  i=k+int(ii[0]);A[[k,i]]=A[[i,k]]
  A[k]=A[k]*pow(int(A[k,j]),-1,p)%p
  v=A[:,j].copy();v[k]=0;A=(A-v[:,None]*A[k])%p;piv.append(j);k+=1
  if k==m:break
 return A,piv
def rank(A,p):return len(rref(A,p)[1])
def null(A,p):
 E,P=rref(A,p);n=A.shape[1];Q=[j for j in range(n) if j not in P];N=np.zeros((n,len(Q)),dtype=np.int64)
 N[Q,range(len(Q))]=1; N[P,:]=-E[:len(P),Q]%p
 assert not np.any(np.array(A,dtype=np.int64)@N%p);return N
def row(x,y,z):return np.einsum('i,j,k->ijk',x,y,z).ravel()
