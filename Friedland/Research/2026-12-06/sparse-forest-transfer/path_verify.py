"""Actual grouped residual with shared coefficients: interval support + exact prefix elimination."""
import numpy as np
from numba import njit
from math import ceil

@njit
def rref(A,p):
 A=A.copy()%p; m,n=A.shape; piv=[];k=0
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
 A=np.array(A,dtype=np.int64);M,P=rref(A,p);n=A.shape[1];F=[i for i in range(n) if i not in P];K=np.zeros((len(F),n),np.int64);K[np.arange(len(F)),F]=1
 if P:K[:,P]=-M[:len(P),F].T%p
 return K

def rank(A,p):return len(rref(np.array(A,dtype=np.int64),p)[1])
def basis_rows(A,p):
 M,P=rref(A,p);return M[:len(P)]

def blocks(B,C,Y,Z,p):
 q,n,U=B.shape;V=C.shape[-1];t=len(Y);out=[]
 for h in range(n):
  i=(h-1)%n
  cols=[np.outer(B[j,k]-B[j,h],C[j,k]-C[j,h]).ravel() for j in range(q) for k in range(n) if k!=h]
  cols += [np.outer(B[k,i]-B[k,h],C[j,i]-C[j,h]).ravel() for j in range(q) for k in range(q) if j!=k]
  PB=np.hstack((-B[:,h].T,np.eye(U,dtype=np.int64)));PC=np.hstack((-C[:,h].T,np.eye(V,dtype=np.int64)))
  yh=Y@PB.T%p;zh=Z@PC.T%p
  cols += [np.outer(y,z).ravel() for y,z in zip(yh,zh)]
  K=null(cols,p)
  F=PB.T@K.reshape(-1,U,V)@PC%p
  E=np.stack([np.concatenate((Z[j]@F.transpose(0,2,1),Y[j]@F),axis=1)%p for j in range(t)])
  out.append(E)
 return np.array(out) # n,t,d,u+v

def alloc(n,t,d,mode=0):
 # Each mark interval length floor/ceil(nd/t), >=d, <=S.
 if mode==0:cut=[j*n*d//t for j in range(t+1)]
 elif mode==1:cut=[(j*n*d+t-1)//t for j in range(t+1)]
 elif mode==2:
  a,b=divmod(n*d,t);cut=[0]
  for j in range(t):cut.append(cut[-1]+a+(j<b))
 else:raise ValueError(mode)
 W=np.zeros((n,t),int)
 for h in range(n):
  for a in range(t):W[h,a]=max(0,min((h+1)*d,cut[a+1])-max(h*d,cut[a]))
 assert np.all(W.sum(axis=1)==d) and np.all((W>0).sum(axis=1)<=2)
 return W

def matrix(E,X,p):
 n,t,d,s=E.shape
 return (E.transpose(0,2,1,3)*X[:,None,:,None]%p).reshape(n*d,t*s)

def eliminate(E,W,p):
 n,t,d,s=E.shape;cnt=(W>0).sum(axis=1)
 prev=None;V=np.zeros((0,0),dtype=np.int64);hidden=0;private_bad=0;boundary_bad=0;steps=[]
 for a in range(t):
  rows=np.flatnonzero(W[:,a]);priv=[h for h in rows if cnt[h]==1];left=next((h for h in rows if a>0 and W[h,a-1]),None);right=next((h for h in rows if a+1<t and W[h,a+1]),None)
  assert left==prev and (left is None or left!=right)
  P=E[priv,a].reshape(-1,s).T.copy();r=rank(P,p);loss=len(priv)*d-r;hidden+=loss;private_bad+=int(loss>0)
  Q=null(P.T,p) # quotient image of private variables
  L=(Q@E[left,a].T@V.T)%p if left is not None else np.zeros((len(Q),0),dtype=np.int64)
  R=(Q@E[right,a].T)%p if right is not None else np.zeros((len(Q),0),dtype=np.int64)
  N=null(np.hstack((L,R)),p);Vnew=basis_rows(N[:,L.shape[1]:],p)
  inc=len(N)-len(Vnew);hidden+=inc;boundary_bad+=int(inc>0)
  steps.append((len(priv),loss,len(V),len(Vnew),inc,rank(L,p),rank(R,p)))
  V=Vnew;prev=right
 assert prev is None and len(V)==0
 return hidden,private_bad,boundary_bad,steps

def cases():
 # moderate critical forms, include controls; no all-dimensional inference.
 for u in range(3,12):
  for v in range(u,17):
   for n in range(v,min(30,(u-1)*(v-1))+1):
    S=u+v-2;r=ceil(n*u*v/(n+S));q,t=divmod(r,n);d=u*v-q*(n+S)-t
    if q>=1 and t>=1 and d>=2 and n*d<=t*S:
     yield n,u,v,q,t,d

def main():
 allcs=list(cases()); cs=allcs[:10]+allcs[10::24]; print('cases',len(cs),'from',len(allcs),flush=True)
 rng=np.random.default_rng(2026120619)
 for p in (1009,1013):
  pathfull=densefull=privatebad=boundarybad=mode2full=0;fail=[];compare=0;maxd=0
  for n,u,v,q,t,d in cs:
   B=rng.integers(0,p,(q,n,u-q));C=rng.integers(0,p,(q,n,v-q));Y=rng.integers(0,p,(t,u));Z=rng.integers(0,p,(t,v));E=blocks(B,C,Y,Z,p)
   assert E.shape==(n,t,d,u+v),(n,u,v,q,t,d,E.shape)
   W=alloc(n,t,d);X=(W>0).astype(int);delta,pb,bb,steps=eliminate(E,W,p)
   actual=n*d-rank(matrix(E,X,p),p);assert delta==actual
   dense=n*d-rank(matrix(E,rng.integers(1,p,(n,t)),p),p)
   assert dense<=delta or dense==1 # fixed random specialization not a generic inequality
   compare+=1;pathfull+=delta==0;densefull+=dense==0;privatebad+=pb>0;boundarybad+=bb>0;maxd=max(maxd,d)
   if delta:
    best=delta
    for mode in (1,2):
     W2=alloc(n,t,d,mode);delta2,pb2,bb2,st=eliminate(E,W2,p);assert delta2==n*d-rank(matrix(E,W2>0,p),p);best=min(best,delta2)
    mode2full+=best==0
    if len(fail)<30:fail.append((n,u,v,q,t,d,delta,pb,bb,best,dense,steps))
  print('prime',p,'comparisons',compare,'pathfull',pathfull,'densefull',densefull,'privatebad',privatebad,'boundarybad',boundarybad,'alternative_cuts_recover',mode2full,'maxd',maxd,flush=True)
  for f in fail:print('failure',f,flush=True)
if __name__=='__main__':main()
