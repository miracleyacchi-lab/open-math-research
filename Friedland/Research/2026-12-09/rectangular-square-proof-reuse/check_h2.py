"""Actual two-column/one-shared-label H2 residual checks over prime fields."""
import numpy as np
from check import ceildiv,rank

def rref(A,p):
 A=np.array(A,dtype=np.int64)%p; m,n=A.shape;k=0; piv=[]
 for j in range(n):
  ids=np.flatnonzero(A[k:,j])
  if not len(ids):continue
  i=k+int(ids[0]);A[[k,i]]=A[[i,k]]
  A[k]=A[k]*pow(int(A[k,j]),-1,p)%p
  v=A[:,j].copy();v[k]=0;A=(A-v[:,None]*A[k])%p;piv.append(j);k+=1
  if k==m:break
 return A,piv

def null(A,p):
 E,P=rref(A,p);n=A.shape[1];Q=[j for j in range(n) if j not in P];N=np.zeros((n,len(Q)),dtype=np.int64)
 N[Q,range(len(Q))]=1;N[P,:]=-E[:len(P),Q]%p;assert not np.any(A@N%p);return N

def system(b,c,p):
 r=ceildiv(3*b*c,b+c+1);v=3*b-r;L=b+1;sigma=r*L-c*v;d=2*v-2*L
 assert 0<=d<L
 rng=np.random.default_rng(20261209+100*b+c)
 X=rng.integers(0,1009,(r,3),dtype=np.int64);Y=rng.integers(0,1009,(r,b),dtype=np.int64);Z=rng.integers(0,1009,(r,c),dtype=np.int64)
 Z[:2,2:]=0;Z[3:,:2]=0;Z[:2,:2]=np.eye(2,dtype=np.int64);Z[2,:2]=1
 R=np.einsum('ni,nj->nij',X,Y).reshape(r,3*b)
 V=null(R,p);assert V.shape==(3*b,v)
 Q=[]
 for x,y in zip(X,Y):
  M=np.concatenate([np.einsum('ij,k->ijk',np.eye(3,dtype=np.int64),y).reshape(3,3*b),np.einsum('i,jk->jik',x,np.eye(b,dtype=np.int64)).reshape(b,3*b)])@V%p
  E,P=rref(M,p);assert len(P)==L;Q.append(E[:L])
 def row(i,z):return np.concatenate([int(t)*Q[i] for t in z],axis=1)%p
 A=np.concatenate([row(i,Z[i,:2]) for i in range(2)],axis=0);U=null(A,p);assert U.shape[1]==d
 B=np.concatenate([row(i,Z[i,2:]) for i in range(3,r)],axis=0);K=null(B,p);h=max(0,L-d-sigma)
 D=row(2,Z[2,:2])@U%p;E=row(2,Z[2,2:])@K%p
 C=np.concatenate([D,E],axis=1);rk=rank(C,p);dr=rank(D,p)
 assert dr==d
 assert K.shape[1]>=h
 print('H2',b,c,'p',p,'r',r,'d',d,'core',K.shape[1],'h',h,'receiver',rk,'corank',C.shape[1]-rk,flush=True)
 return C.shape[1]==rk

if __name__=='__main__':
 cases=[(5,7),(6,8),(8,11),(10,14),(14,18),(16,20),(18,22),(21,24),(23,29),(23,33)]
 ok=0
 for b,c in cases:
  for p in [1009,1013]:ok+=system(b,c,p)
 print('full shared-label systems',ok,'/',2*len(cases),flush=True)
