import numpy as np
from verify import null, rank, rr

def inverse(A,p):
 n=A.shape[0];B,piv=rr(np.hstack((A,np.eye(n,dtype=np.int64))),p);assert list(piv)==list(range(n));return B[:,n:]

def local_check(X,Y,m,k,d,p,rng):
 r,u=X.shape;v=Y.shape[1];l=m+k;S=u+v-2;assert r==u*v-S-d
 H=null(np.einsum('ri,rj->rij',X,Y).reshape(r,u*v),p)
 if H.shape[1]!=S+d:return False
 K=[];Q=[]
 for i in range(l):
  A=H[list(range(i*v,(i+1)*v))+list(range(i,u*v,v)),:];Q.append(A);K.append(null(A,p))
 if any(B.shape[1]!=d for B in K):return False
 Z=rng.integers(0,p,(m,k));M=np.vstack([np.hstack([Z[h,a]*(Q[m+a]@K[h])%p for h in range(m)]) for a in range(k)])
 return rank(M,p)==m*d

def mixed(m,k,a,b,p,rng):
 l=m+k;A=a+b;e=k*A//m;h=A+e;d0=k*(2*l-2)//m;d=d0+e;u=l+a;v=l+b;r0=l*l-(2*l-2)-d0;assert 0<e and A<m
 X=np.zeros((r0,u),dtype=np.int64);Y=np.zeros((r0,v),dtype=np.int64)
 X[:l,:l]=np.eye(l,dtype=np.int64);Y[:l,:l]=np.eye(l,dtype=np.int64)
 X[l:,:l]=rng.integers(0,p,(r0-l,l));Y[l:,:l]=rng.integers(0,p,(r0-l,l));xs=list(X);ys=list(Y)
 for i in range(l,u):
  for j in range(l,v):
   x=np.zeros(u,dtype=np.int64);y=np.zeros(v,dtype=np.int64);x[i]=1;y[j]=1;xs.append(x);ys.append(y)
 V=np.array([[pow(j+1,i,p) for j in range(h)] for i in range(A)],dtype=np.int64)
 C=rng.integers(1,p,(l,l));
 if rank(C,p)!=l:return False
 G=inverse(C,p)
 for j in range(l):
  N=null(V[:,j].reshape(1,A),p) if j<h else np.eye(A,dtype=np.int64)
  for w in N.T:
   x=np.r_[G[j],w[:a]];y=np.r_[G[j],w[a:]];xs.append(x);ys.append(y)
 return local_check(np.array(xs),np.array(ys),m,k,d,p,rng)

def global_check(u,v,n,r,m,k,p,rng):
 t=r-n;S=u+v-2;d=u*v-r-S;assert n*k==t*m and n%m==0 and n*d==t*S
 X=rng.integers(0,p,(r,u));Y=rng.integers(0,p,(r,v));H=null(np.einsum('ri,rj->rij',X,Y).reshape(r,u*v),p)
 if H.shape[1]!=S+d:return False
 K=[];Q=[]
 for i in range(r):
  T=np.vstack([np.kron(np.eye(u,dtype=np.int64),Y[i:i+1]),np.kron(X[i:i+1],np.eye(v,dtype=np.int64))]);A=T@H%p;Q.append(A);K.append(null(A,p))
 if any(B.shape[1]!=d for B in K):return False
 for j in range(n//m):
  Z=rng.integers(0,p,(m,k));M=np.vstack([np.hstack([Z[h,a]*(Q[n+j*k+a]@K[j*m+h])%p for h in range(m)]) for a in range(k)])
  if rank(M,p)!=m*d:return False
 return True

if __name__=='__main__':
 for p in (1009,1013):
  rng=np.random.default_rng(p+61207)
  cases=[(5,3,1,1),(7,3,2,1),(8,5,1,1),(8,3,2,1),(10,4,2,2),(12,7,2,3)]
  for m,k,a,b in cases:assert any(mixed(m,k,a,b,p,rng) for _ in range(8)),(p,m,k,a,b)
  print('GF',p,'actual mixed-arm growth',len(cases),'PASS',flush=True)
  for u,v,n,r,m,k in [(9,13,45,81,5,4),(11,15,96,132,8,3)]:
   assert any(global_check(u,v,n,r,m,k,p,rng) for _ in range(8)),(p,u,v,n)
   print('GF',p,'global exact compressed',u,v,n,'rank',n*(u*v-r-u-v+2),'PASS',flush=True)
