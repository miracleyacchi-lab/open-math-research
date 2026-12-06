"""Independent full tangent matrix, actual finite factors (not quotient or local jet)."""
import numpy as np
from numba import njit
@njit
def rank(A,p):
 A=A.copy()%p;m,n=A.shape;k=0
 inv=np.zeros(p,np.int64);inv[1]=1
 for z in range(2,p):inv[z]=p-(p//z)*inv[p%z]%p
 for j in range(n):
  if k==m:break
  i=k
  while i<m and A[i,j]==0:i+=1
  if i==m:continue
  for l in range(j,n):A[k,l],A[i,l]=A[i,l],A[k,l]
  for i in range(k+1,m):
   if A[i,j]:
    v=A[i,j]*inv[A[k,j]]%p
    for l in range(j,n):A[i,l]=(A[i,l]-v*A[k,l])%p
  k+=1
 return k

def main():
 rng=np.random.default_rng(2026120615)
 for p in (1009,1013):
  for u,v,n,q in [(5,8,8,2),(6,8,11,2),(6,9,13,2),(5,14,17,2),(5,12,14,2),(3,4,5,1),(3,3,3,1)]:
   U=u-q;V=v-q;B=rng.integers(0,p,(q,n,U));C=rng.integers(0,p,(q,n,V));I=np.eye(n,dtype=np.int64);P=np.roll(I,1,axis=0);J=[]
   def add(x,y,z):
    J.extend([np.einsum('i,j,k->ijk',e,y,z).ravel() for e in I])
    J.extend([np.einsum('i,j,k->ijk',x,e,z).ravel() for e in np.eye(u,dtype=np.int64)])
    J.extend([np.einsum('i,j,k->ijk',x,y,e).ravel() for e in np.eye(v,dtype=np.int64)])
   for j in range(q):
    T=(I+2*j*P)%p;assert rank(T,p)==n
    for h in range(n):add(T[:,h],np.r_[np.eye(q,dtype=np.int64)[j],B[j,h]],np.r_[np.eye(q,dtype=np.int64)[j],C[j,h]])
   add(rng.integers(0,p,n),rng.integers(0,p,u),rng.integers(0,p,v))
   R=rank(np.array(J),p);N=n*u*v
   assert R==N-(1 if (u,v,n)==(3,3,3) else 0)
   print('literal',p,(u,v,n),'rank',R,'ambient',N,flush=True)
if __name__=='__main__':main()
