"""Exact controls of two-sided Laurent transfer over prime fields."""
import numpy as np
from gate import params, gate, rank_bound

def rr(M,p):
 A=np.array(M,dtype=np.int64)%p; m,n=A.shape;k=0;I=[]
 for j in range(n):
  a=np.flatnonzero(A[k:,j])
  if len(a)==0:continue
  i=k+int(a[0]);A[[k,i]]=A[[i,k]]
  A[k]=A[k]*pow(int(A[k,j]),-1,p)%p
  c=A[:,j].copy();c[k]=0;A=(A-c[:,None]*A[k])%p
  I.append(j);k+=1
  if k==m:break
 return A,I

def rank(A,p):return len(rr(A,p)[1])
def inv(A,p):
 n=len(A);R,I=rr(np.c_[A,np.eye(n,dtype=np.int64)],p);B=R[:,n:];assert I==list(range(n)) and np.array_equal(A@B%p,np.eye(n,dtype=np.int64));return B

def null(A,p):
 R,I=rr(A,p);J=[j for j in range(A.shape[1]) if j not in I];N=np.zeros((A.shape[1],len(J)),np.int64);N[J,np.arange(len(J))]=1;N[I,:]=-R[:len(I),J]%p;assert not np.any(A@N%p);return N

def offsets(s):return np.cumsum([0]+list(s))
def ev(x,a,b,p):return np.array([[pow(int(t),e,p) for e in range(a,b+1)] for t in x],dtype=np.int64)

def bal(n,k):a,b=divmod(n,k);return [a+1]*b+[a]*(k-b)

def packing(h,H,J,j):
 M=np.zeros((H,h),np.int64);N=M.copy();blocks=[]
 if h<H and J>j:
  a=b=0
  for t in bal(h,H-h):
   M[b:b+t,a:a+t]=np.eye(t,dtype=np.int64);N[b+1:b+t+1,a:a+t]=np.eye(t,dtype=np.int64)
   blocks.append((list(range(b,b+t+1)),list(range(a,a+t))));a+=t;b+=t+1
 elif h>H and J<j:
  a=b=0
  for t in bal(H,h-H):
   M[b:b+t,a:a+t]=np.eye(t,dtype=np.int64);N[b:b+t,a+1:a+t+1]=np.eye(t,dtype=np.int64)
   blocks.append((list(range(b,b+t)),list(range(a,a+t+1))));a+=t+1;b+=t
 else:
  m=min(h,H);M[:m,:m]=np.eye(m,dtype=np.int64);blocks=[(list(range(H)),list(range(h)))]
 return M,N,blocks

def control(b,c,p,direct=False,full=False):
 r,pl,q,u,v,k,l=params(b,c);ok,(d,h,H,j,J,K,C,R)=gate(b,c);assert ok and min(h,H,j,J)>0 and r<p and p%3==2
 S=[d+1]*h+[d]*H;T=[d+1]*j+[d]*J
 x=np.arange(1,r+1,dtype=np.int64);rng=np.random.default_rng(20261210+10000*b+c)
 alpha=rng.integers(0,1009,(r,k),dtype=np.int64);beta=rng.integers(0,1009,(r,l),dtype=np.int64)
 E=np.concatenate([alpha[:,i,None]*ev(x,-1,3*s,p)%p for i,s in enumerate(S)],axis=1);Ei=inv(E,p)
 off=offsets([3*s+2 for s in S]);aoff=offsets(S);poff=offsets([s+1 for s in S]);Ac=[];F=np.zeros((pl,r),np.int64)
 for i,s in enumerate(S):
  Ac.extend(off[i]+3*a+1 for a in range(s))
  for a in range(s+1):F[poff[i]+a,off[i]+3*a]=1
 A=E[:,Ac];free=[off[i+1]-1 for i in range(h)];first=poff[h:k];last=poff[h+1:k+1]-1
 highfirst=aoff[:h];highlast=aoff[1:h+1]-1
 Mp,Mm,blocks=packing(h,H,J,j)
 W=Ei@(ev(x,-2,-2,p)*A[:,highfirst]%p)%p
 F[np.ix_(first,free)]=Mp
 if d>=1:
  F[np.ix_(last,free)]=(Mm-F[last]@W)@inv(W[free],p)%p
 else:
  assert h<=2*H and np.array_equal(first,last)
  low=np.arange(off[h],r);_,I=rr(W[low].T,p);assert len(I)==h
  piv=low[I]
  F[np.ix_(first,piv)]=(F[np.ix_(first,piv)]+(Mm-F[first]@W)@inv(W[piv],p))%p
 P=F@Ei%p;assert rank(np.r_[P,P*x],p)==2*pl and not np.any(P@A%p) and not np.any(P@(x[:,None]*A)%p)
 E=np.concatenate([beta[:,i,None]*ev(x,-1,3*t-1,p)%p for i,t in enumerate(T)],axis=1);Ei=inv(E,p)
 off=offsets([3*t+1 for t in T]);boff=offsets([t+1 for t in T]);qoff=offsets(T);Qc=[];Bc=[]
 for i,t in enumerate(T):
  Qc.extend(off[i]+3*a+1 for a in range(t));Bc.extend(off[i]+3*a for a in range(t+1))
 Q=E[:,Qc].T;B=Ei.T[:,Bc];assert rank(np.r_[Q,Q*x],p)==2*q and not np.any(Q@B%p) and not np.any(Q@(x[:,None]*B)%p)
 def mom(P,A,e):return P@(ev(x,e,e,p)*A%p)%p
 L={e:mom(P,A,e) for e in (-3,-2,-1,2,3,4)};Rr={e:mom(Q,B,e) for e in (-3,-2,-1,2,3,4)}
 X=np.zeros((pl,u),np.int64);Y=X.copy();Z=np.zeros((q,v),np.int64);W=Z.copy()
 for i,s in enumerate(S):
  X[poff[i]:poff[i]+s,aoff[i]:aoff[i+1]]=np.eye(s,dtype=np.int64);Y[poff[i]+1:poff[i+1],aoff[i]:aoff[i+1]]=np.eye(s,dtype=np.int64)
 for i,t in enumerate(T):
  Z[qoff[i]:qoff[i+1],boff[i]:boff[i]+t]=np.eye(t,dtype=np.int64);W[qoff[i]:qoff[i+1],boff[i]+1:boff[i+1]]=np.eye(t,dtype=np.int64)
 assert np.array_equal(X,L[-1]) and np.array_equal(Y,L[2]) and np.array_equal(Z,Rr[-1]) and np.array_equal(W,Rr[2])
 assert np.array_equal(L[3][np.ix_(first,highlast)],Mp) and np.array_equal(L[-2][np.ix_(last,highfirst)],Mm)
 assert not np.any(L[3][:,[i for i in range(u) if i not in aoff[1:]-1]]) and not np.any(L[-2][:,[i for i in range(u) if i not in aoff[:-1]]])
 rfirst=qoff[:j];rlast=qoff[1:j+1]-1;bfirst=boff[j:l];blast=boff[j+1:l+1]-1
 Np=Rr[3][np.ix_(rlast,bfirst)];Nm=Rr[-2][np.ix_(rfirst,blast)]
 # Validate the actual projected transfer on all small basis vectors or a fixed large-case subset.
 pairs=[(i,t) for i in range(h) for t in range(J)] if K<=100 else [(0,0),(h-1,J-1),(h//2,J//2)]
 for i,t in pairs:
  rows=aoff[i]+np.arange(d+1);js=np.arange(d,-1,-1);sign=(-1)**js;cols=boff[j+t]+js
  base=((L[-1][:,rows]*sign)@Rr[-1][:,cols].T+(L[2][:,rows]*sign)@Rr[2][:,cols].T)%p;assert not np.any(base)
  add=sum((L[a][:,rows]*sign)@Rr[e][:,cols].T for a,e in [(2,4),(3,3),(4,2),(-1,-3),(-2,-2),(-3,-1)])%p
  proj=sum((-1)**(d-z)*add[np.ix_(first+z,rlast-z)] for z in range(d+1))%p
  assert np.array_equal(proj,(-1)**d*(np.outer(Mp[:,i],Np[:,t])+np.outer(Mm[:,i],Nm[:,t]))%p)
 D=np.zeros((r,J),np.int64)
 for t in range(J):
  for z in range(d+1):D[:,t]=(D[:,t]+(-1)**z*ev(x,3*(d-z),3*(d-z),p).ravel()*B[:,boff[j+t]+z])%p
 assert rank(D,p)==J
 totalrank=0;diag=[]
 for outs,ins in blocks:
  if not ins:continue
  block=(np.einsum('ai,bj->abij',Mp[np.ix_(outs,ins)],Np)+np.einsum('ai,bj->abij',Mm[np.ix_(outs,ins)],Nm)).reshape(len(outs)*j,len(ins)*J)%p
  Kb=null(block,p);totalrank+=len(ins)*J-Kb.shape[1]
  diag.append(np.concatenate([alpha[:,i,None]*D%p for i in ins],axis=1)@Kb%p)
 assert totalrank>=R
 G=np.concatenate(diag,axis=1);assert G.shape[1]==K-totalrank and rank(G,p)==K-totalrank
 print('literal',b,c,r,p,'d',d,'K/C',K,C,'transfer',totalrank,'bound',R,'residual',K-totalrank,'diag',rank(G,p),'projected checks',len(pairs),flush=True)
 if full:
  def prod(a,e):return np.einsum('ia,jb->ijab',L[a],Rr[e]).reshape(pl*q,u*v)%p
  Tjet=sum(prod(a,e) for a,e in [(-1,-1),(2,2),(2,4),(3,3),(4,2),(-1,-3),(-2,-2),(-3,-1)])%p
  rk=rank(np.r_[Tjet,np.einsum('ia,ib->iab',A,B).reshape(r,u*v)],p);assert rk==u*v;print('full jet eta=1',rk,u*v,flush=True)
 if direct:
  Y=null(P,p);Z=null(Q,p);w=np.array([(pow(int(t),5,p)-pow(int(t),-1,p)+pow(int(t),7,p)-pow(int(t),-3,p))%p for t in x]);X=np.stack([np.ones_like(x),x,(x*x+w)%p],axis=1);cols=[]
  for xx,y,z in zip(X,Y,Z):
   cols.extend(np.einsum('i,j,k->ijk',a,y,z).ravel() for a in np.eye(3,dtype=np.int64));cols.extend(np.einsum('i,j,k->ijk',xx,a,z).ravel() for a in np.eye(b,dtype=np.int64));cols.extend(np.einsum('i,j,k->ijk',xx,y,a).ravel() for a in np.eye(c,dtype=np.int64))
  rk=rank(np.stack(cols,axis=1),p);assert rk==3*b*c;print('original eta=epsilon=1',rk,3*b*c,flush=True)

if __name__=='__main__':
 import sys
 cases=[(14,20),(24,35),(83,119),(105,145),(153,220),(163,194)]
 if len(sys.argv)>1:cases=[tuple(map(int,x.split(','))) for x in sys.argv[1:]]
 for b,c in cases:
  for p in (1013,1019):control(b,c,p,direct=b<=14,full=b<=14)
