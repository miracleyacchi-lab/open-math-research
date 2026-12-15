"""Self-contained unchanged extracted modular functions from G39/G41/G50."""
# Radial quotient exact modular row elimination on eight small example witnesses.
import numpy as np
from pathlib import Path
import json
P=1009
def rank_reduce(mat,full=False):
 A=np.array(mat,dtype=np.int64,copy=True)%P
 row=0;piv=[]
 for j in range(A.shape[1]):
  loc=np.flatnonzero(A[row:,j])
  if not len(loc):continue
  i=row+int(loc[0]);A[[row,i]]=A[[i,row]]
  A[row,j:]=A[row,j:]*pow(int(A[row,j]),-1,P)%P
  if row+1<len(A):A[row+1:,j:]=(A[row+1:,j:]-A[row+1:,j,None]*A[row,None,j:])%P
  piv.append(j);row+=1
  if row==len(A):break
 if full:
  for i,j in reversed(list(enumerate(piv))):
   A[:i,j:]=(A[:i,j:]-A[:i,j,None]*A[i,None,j:])%P
 return row,A,piv

def kernel(A):
    a=np.asarray(A,dtype=np.int64)
    r,red,piv=rank_reduce(a,True)
    free=sorted(set(range(a.shape[1]))-set(piv))
    N=np.zeros((a.shape[1],len(free)),dtype=np.int64)
    N[free,np.arange(len(free))]=1
    N[piv,:]=-red[:r,free]%P
    assert not ((a@N)%P).any()
    return N
def inv(a):
    a=np.asarray(a,dtype=np.int64)%P;n=a.shape[0];assert a.shape==(n,n)
    r,R,p=rank_reduce(np.concatenate((a,np.eye(n,dtype=np.int64)),axis=1),True)
    assert p[:n]==list(range(n));return R[:n,n:]
def fast_rank(A,bs=64):
 A=np.asarray(A,dtype=np.int64)%P;total=0
 while A.shape[0] and A.shape[1]:
  b=min(bs,A.shape[1]);X=A[:,:b].copy();order=np.arange(len(A));r=0;cols=[]
  for j in range(b):
   ids=np.flatnonzero(X[r:,j])
   if not len(ids):continue
   i=r+int(ids[0]);X[[r,i]]=X[[i,r]];order[[r,i]]=order[[i,r]]
   X[r,j:]=X[r,j:]*pow(int(X[r,j]),-1,P)%P
   X[r+1:,j:]=(X[r+1:,j:]-X[r+1:,j,None]*X[r,None,j:])%P
   r+=1;cols.append(j)
   if r==len(A):break
  total+=r
  if not r:A=A[:,b:];continue
  if r==len(A) or b==A.shape[1]:break
  a=A[order[:r]][:,cols];c=A[order[r:]][:,cols]
  coef=(c.astype(float)@inv(a).astype(float)).astype(np.int64)%P
  right=A[order[:r],b:];base0=A[order[r:],b:]
  # coefficient sums <=64*(1008)^2, exact in binary64 including each product.
  A=(base0-(coef.astype(float)@right.astype(float)).astype(np.int64))%P
 return total
