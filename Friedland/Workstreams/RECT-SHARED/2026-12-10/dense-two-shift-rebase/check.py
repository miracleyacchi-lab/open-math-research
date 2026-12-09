"""Dense rebasing of the two-shift pencil, exact finite-field checks."""
import numpy as np
from numba import njit
from gate import params,gates,global_gate
@njit
def rr(M,p):
 A=M.copy()%p;m,n=A.shape;k=0;I=np.empty(min(m,n),np.int64)
 for j in range(n):
  i=k
  while i<m and A[i,j]==0:i+=1
  if i==m:continue
  for l in range(n):A[k,l],A[i,l]=A[i,l],A[k,l]
  v=A[k,j];z=1;e=p-2
  while e:
   if e%2:z=z*v%p
   v=v*v%p;e//=2
  for l in range(j,n):A[k,l]=A[k,l]*z%p
  for i in range(m):
   if i!=k:
    z=A[i,j]
    if z:
     for l in range(j,n):A[i,l]=(A[i,l]-z*A[k,l])%p
  I[k]=j;k+=1
  if k==m:break
 return A,I[:k]
def rank(A,p):return len(rr(A,p)[1])
def inv(A,p):
 n=len(A);B,I=rr(np.c_[A,np.eye(n,dtype=np.int64)],p);R=B[:,n:];assert np.array_equal(A@R%p,np.eye(n,dtype=np.int64));return R
def null(A,p):
 E,I=rr(A,p);n=A.shape[1];J=np.array([i for i in range(n) if i not in I],np.int64);N=np.zeros((n,len(J)),np.int64);N[J,np.arange(len(J))]=1;N[I,:]=-E[:len(I),J]%p;assert not np.any(A@N%p);return N
def bal(n,k):a,b=divmod(n,k);return [a+1]*b+[a]*(k-b)
def test(b,c,p,direct=False):
 r,pl,q,u,v,k,l=params(b,c);assert global_gate(b,c) and r<p and p%3==2
 S=bal(u,k);T=bal(q,l);x=np.arange(1,r+1,dtype=np.int64);rng=np.random.default_rng(20261210+10000*b+c)
 def ev(lo,hi):return np.array([[pow(int(z),e,p) for e in range(lo,hi+1)] for z in x],np.int64)
 beta=rng.integers(0,1009,(r,l),dtype=np.int64);K=np.concatenate([beta[:,j,None]*ev(-1,3*t-1)%p for j,t in enumerate(T)],axis=1);assert K.shape==(r,r)
 C=[];E=[];Em=[];Ep=[];o=0
 for t in T:
  C.extend(o+3*j+1 for j in range(t));Em.extend(o+3*j for j in range(t));Ep.extend(o+3*j+3 for j in range(t));E.extend(o+3*j for j in range(t+1));o+=3*t+1
 Q=K[:,C].T;B=inv(K,p).T[:,E];assert rank(np.concatenate([Q,Q*x],axis=0),p)==2*q;assert not np.any(Q@B%p) and not np.any(Q@(x[:,None]*B)%p)
 R1=(Q*ev(-1,-1).ravel())@B%p;R2=(Q*(x*x%p))@B%p
 assert np.array_equal(R1,np.eye(r,dtype=np.int64)[Em][:,E]) and np.array_equal(R2,np.eye(r,dtype=np.int64)[Ep][:,E])
 blocks=[];cursor=0;sub=0
 for s in S:
  D=[];o=0
  for t in T:
   for d in range(t,s):
    z=np.zeros(r,np.int64)
    for j in range(t+1):z=(z+(-1)**j*ev(3*(d-j),3*(d-j)).ravel()*B[:,o+j])%p
    D.append(z)
   o+=t+1
  if D:
   D=np.stack(D,axis=1);n=D.shape[1];assert rank(D[cursor:cursor+n],p)==n,(b,c,p,s,cursor,n);sub+=1;cursor+=n
  else:D=np.zeros((r,0),np.int64)
  blocks.append(D)
 assert cursor<=r
 alpha=rng.integers(0,1009,(r,k),dtype=np.int64);cols=[];ac=[];des=[];L1=np.zeros((pl,u),np.int64);L2=L1.copy();p0=u0=0
 for i,s in enumerate(S):
  if s:
   W=alpha[:,i,None]*ev(-1,3*s-1)%p;cols.append(W);ac.extend(W[:,3*j+1] for j in range(s))
   for e in range(-1,3*s):
    f=np.zeros(pl,np.int64)
    if e%3==2:f[p0+(e+1)//3]=1
    des.append(f)
   L1[p0:p0+s,u0:u0+s]=np.eye(s,dtype=np.int64);L2[p0+1:p0+s+1,u0:u0+s]=np.eye(s,dtype=np.int64)
  p0+=s+1;u0+=s
 KL=np.concatenate(cols,axis=1);A=np.stack(ac,axis=1);F=np.stack(des,axis=1);_,I=rr(KL.T,p);assert len(I)==KL.shape[1]
 P=np.zeros((pl,r),np.int64);P[:,I]=F@inv(KL[I],p)%p;N=null(KL.T,p);P=(P+rng.integers(0,1009,(pl,N.shape[1]),dtype=np.int64)@N.T)%p
 assert np.array_equal(P@KL%p,F) and rank(np.concatenate([P,P*x],axis=0),p)==2*pl
 assert not np.any(P@A%p) and not np.any(P@(x[:,None]*A)%p)
 assert np.array_equal(P@(ev(-1,-1)*A%p)%p,L1) and np.array_equal(P@((x*x%p)[:,None]*A%p)%p,L2)
 D=np.concatenate([alpha[:,i,None]*d%p for i,d in enumerate(blocks)],axis=1);dr=rank(D,p);assert dr==cursor
 if u*v<=800:
  J=(np.einsum('ia,jb->ijab',L1,R1)+np.einsum('ia,jb->ijab',L2,R2)).reshape(pl*q,u*v)%p
  assert rank(J,p)==u*v-cursor;assert rank(np.concatenate([np.einsum('ia,ib->iab',A,B).reshape(r,u*v)%p,J],axis=0),p)==u*v
 print('dense',b,c,r,p,'old',gates(b,c),'kernel',cursor,'diag',dr,'subset checks',sub,'free left',N.shape[1],flush=True)
 if direct:
  Y=null(P,p);Z=null(Q,p);w=np.array([(pow(int(t),5,p)-pow(int(t),-1,p))%p for t in x],np.int64);X=np.stack([np.ones_like(x),x,(x*x+w)%p],axis=1);cols=[]
  for xx,y,z in zip(X,Y,Z):
   cols.extend(np.einsum('i,j,k->ijk',d,y,z).ravel() for d in np.eye(3,dtype=np.int64));cols.extend(np.einsum('i,j,k->ijk',xx,d,z).ravel() for d in np.eye(b,dtype=np.int64));cols.extend(np.einsum('i,j,k->ijk',xx,y,d).ravel() for d in np.eye(c,dtype=np.int64))
  rk=rank(np.stack(cols,axis=1),p);print('original',b,c,p,rk,3*b*c,flush=True);assert rk==3*b*c
 return sub
if __name__=='__main__':
 cases=[(8,12),(9,14),(15,20),(22,27),(26,32),(32,39),(43,52),(49,55),(55,64),(70,75),(91,94),(100,105),(127,136)];n=ok=direct=0
 for b,c in cases:
  if not global_gate(b,c):print('gate outside',b,c,flush=True);continue
  for p in (1013,1019):
   n+=test(b,c,p,b<=15);ok+=1;direct+=b<=15
 print('completed jets',ok,'subset checks',n,'originals',direct,flush=True)
