"""Exact modular verification of genuine single-cycle line case, not independent block coefficients."""
import numpy as np
from math import ceil
from numba import njit
@njit
def rref(A,p):
 A=A.copy()%p; m,n=A.shape; piv=[]; k=0
 inv=np.zeros(p,np.int64);inv[1]=1
 for z in range(2,p):inv[z]=p-(p//z)*inv[p%z]%p
 for j in range(n):
  if k==m:break
  i=k
  while i<m and A[i,j]==0:i+=1
  if i==m:continue
  for l in range(j,n):A[k,l],A[i,l]=A[i,l],A[k,l]
  z=inv[A[k,j]]
  for l in range(j,n):A[k,l]=A[k,l]*z%p
  for i in range(m):
   if i!=k and A[i,j]:
    z=A[i,j]
    for l in range(j,n):A[i,l]=(A[i,l]-z*A[k,l])%p
  piv.append(j);k+=1
 return A,piv

def null(A,p):
 A,P=rref(np.array(A,dtype=np.int64),p);n=A.shape[1];F=[i for i in range(n) if i not in P];K=np.zeros((len(F),n),np.int64);K[np.arange(len(F)),F]=1
 if P:K[:,P]=-A[:len(P),F].T%p
 return K

def rank(A,p):return len(rref(np.array(A,dtype=np.int64),p)[1])

def bound(n,u,v,q):
 C=u+v-4*q;A=u-2*q;B=v-2*q
 return max(1,min(n-1,C-2,2*q+1+min(q,A-1)+min(q,B-1),(C+2*q)//2))

def blocks(B,C,Y,Z,p):
 q,n,U=B.shape;V=C.shape[-1];t=len(Y);out=[]
 for h in range(n):
  i=(h-1)%n
  cols=[np.outer(B[j,k]-B[j,h],C[j,k]-C[j,h]).ravel() for j in range(q) for k in range(n) if k!=h]
  cols += [np.outer(B[k,i]-B[k,h],C[j,i]-C[j,h]).ravel() for j in range(q) for k in range(q) if j!=k]
  PB=np.hstack((-B[:,h].T,np.eye(U,dtype=np.int64)));PC=np.hstack((-C[:,h].T,np.eye(V,dtype=np.int64)))
  yh=Y@PB.T%p;zh=Z@PC.T%p
  cols += [np.outer(y,z).ravel() for y,z in zip(yh,zh)]
  K=null(cols,p);assert len(K)==1,(h,K.shape)
  F=PB.T@K[0].reshape(U,V)@PC%p
  out.append(np.concatenate((Z@F.T,Y@F),axis=1)%p)
 return np.array(out)

def cases():
 ans=[]
 for u in range(5,17):
  for v in range(u,24):
   for n in range(v, min(34,(u-1)*(v-1))+1):
    r=(n*u*v+n+u+v-3)//(n+u+v-2);q,t=divmod(r,n)
    if q>=2 and u>=2*q+1 and t>=2 and u*v-q*(n+u+v-2)-t==1:
     ans.append((n,u,v,q,t))
 return ans

def main():
 rng=np.random.default_rng(2026120617)
 cs=cases();print('cases',len(cs),flush=True)
 for p in (1009,1013):
  count=full=cert=0
  for n,u,v,q,t in cs:
   B=rng.integers(0,p,(q,n,u-q));C=rng.integers(0,p,(q,n,v-q));Y=rng.integers(0,p,(t,u));Z=rng.integers(0,p,(t,v));E=blocks(B,C,Y,Z,p)
   R=[rank(E[:,j,:],p) for j in range(t)];m=bound(n,u,v,q);assert min(R)>=m
   X=rng.integers(1,p,(n,t));M=(X[:,:,None]*E%p).reshape(n,-1);r=rank(M,p)
   assert r>=min(n,t*m)
   # pure-residual other marks, still actual graph projection, for single-mark lower bound
   Y[1:,:q]=0;Z[1:,:q]=0;E2=blocks(B,C,Y,Z,p);assert rank(E2[:,0,:],p)>=m
   cert+=t*m>=n;full+=r==n;count+=1
  print('prime',p,'cases',count,'full',full,'theorem_full',cert,'all bounds pass',flush=True)
 for q in range(10,10001):
  n,u,v=5*q-7,3*q-1,4*q-3;t=2;r=n*q+t;S=u+v-2
  assert u*v==q*(n+S)+3 and 0<=r*(n+S)-n*u*v<n+S
  assert 3<=u<=v<=n<=(u-1)*(v-1) and t*bound(n,u,v,q)>=n and t*(2*q+1)<n
 print('infinite-family arithmetic q=10..10000 PASS')
if __name__=='__main__':main()
