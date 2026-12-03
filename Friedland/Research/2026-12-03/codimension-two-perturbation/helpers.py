import numpy as np
from numba import njit

@njit
def rref(M,P):
 M=M.copy()%P;m,n=M.shape;r=0;pv=np.empty(min(m,n),np.int64)
 for j in range(n):
  i=r
  while i<m and M[i,j]==0:i+=1
  if i==m:continue
  for k in range(n):
   v=M[i,k];M[i,k]=M[r,k];M[r,k]=v
  x=M[r,j];inv=1;e=P-2
  while e:
   if e%2:inv=inv*x%P
   x=x*x%P;e//=2
  for k in range(j,n):M[r,k]=M[r,k]*inv%P
  for i in range(m):
   if i!=r:
    v=M[i,j]
    if v:
     for k in range(j,n):M[i,k]=(M[i,k]-v*M[r,k])%P
  pv[r]=j;r+=1
  if r==m:break
 return M,pv[:r]
def rank(M,P):return len(rref(np.asarray(M,np.int64),P)[1])
def null(M,P):
 A,pv=rref(np.asarray(M,np.int64),P);n=A.shape[1];free=[i for i in range(n) if i not in pv];N=np.zeros((n,len(free)),np.int64)
 N[free,range(len(free))]=1;N[pv,:]=-A[:len(pv),free]%P
 assert not np.any(np.asarray(M)@N%P)
 return N

def normals(X,Z,P):
 p,a=X.shape;t=Z.shape[1];E=np.array([np.outer(x,z).ravel() for x,z in zip(X,Z)]);I=np.eye(a,dtype=np.int64);J=np.eye(t,dtype=np.int64)
 return null(E,P),[null(np.vstack([E,[np.outer(x,e).ravel() for e in J],[np.outer(e,z).ravel() for e in I]]),P) for x,z in zip(X,Z)]
def ev(B,x,y,t,P):
 return np.hstack([y[i]*np.einsum('a,atk->tk',x,H.reshape(len(x),t,H.shape[1])) for i,H in enumerate(B)])%P if B else np.zeros((t,0),np.int64)
def stack(rows,D):return np.vstack(rows) if len(rows) else np.zeros((0,D),np.int64)
def jac(X,Y,Z,DX,DY,P):
 a=X.shape[1];b=Y.shape[1];t=Z.shape[1];I=np.eye(a,dtype=np.int64);J=np.eye(b,dtype=np.int64);K=np.eye(t,dtype=np.int64);C=[]
 for x,y,z in zip(X,Y,Z):C.extend([np.einsum('ai,b,t->abti',I,y,z).reshape(a*b*t,a),np.einsum('a,bi,t->abti',x,J,z).reshape(a*b*t,b),np.einsum('a,b,ti->abti',x,y,K).reshape(a*b*t,t)])
 for x,y in zip(DX,DY):C.append(np.einsum('a,b,ti->abti',x,y,K).reshape(a*b*t,t))
 return np.column_stack(C)%P


def evaluated(N,star,t,P):
 return [np.einsum('a,ath->th',star,H.reshape(len(star),t,H.shape[1]))%P for H in N]
def reduced(S,Y,t,P):
 D=sum(H.shape[1] for H in S)
 return stack([np.hstack([int(y)*H%P for y,H in zip(row,S)]) for row in Y],D)
