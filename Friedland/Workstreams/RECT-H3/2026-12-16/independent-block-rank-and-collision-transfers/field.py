"""Exact prime-field rank and inverse."""
import numpy as np
def rank(A,p):
 A=A.copy()%p;r=0
 for j in range(A.shape[1]):
  xs=np.flatnonzero(A[r:,j])
  if len(xs)==0:continue
  k=r+xs[0];A[[r,k]]=A[[k,r]]
  A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,p)%p
  A[r+1:,j:]=(A[r+1:,j:]-A[r+1:,j,None]*A[r,j:])%p
  r+=1
  if r==len(A):break
 return r
def inv(A,p):
 n=len(A);A=np.concatenate([A,np.eye(n,dtype=np.int64)],axis=1)%p
 for j in range(n):
  k=j+np.flatnonzero(A[j:,j])[0];A[[j,k]]=A[[k,j]]
  A[j]=A[j]*pow(int(A[j,j]),-1,p)%p
  for i in range(n):
   if i!=j:A[i]=(A[i]-A[i,j]*A[j])%p
 return A[:,n:]
