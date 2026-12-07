"""Exact modular audit of new large-kernel leading blocks, NOT a full tensor Jacobian."""
import numpy as np
from arithmetic import start,cd
class Basis:
 def __init__(self,n,p): self.n=n;self.p=p;self.rows=np.zeros((n,n),dtype=np.int64);self.piv=[]
 def residual(self,v):
  v=np.asarray(v,dtype=np.int64)%self.p
  if self.piv:v=(v-v[self.piv]@self.rows[:len(self.piv)])%self.p
  return v
 def add_reduced(self,v):
  nz=np.flatnonzero(v)
  if not len(nz):return False
  j=int(nz[0]);r=len(self.piv);v=v*pow(int(v[j]),-1,self.p)%self.p
  self.rows[:r]=(self.rows[:r]-self.rows[:r,j,None]*v)%self.p;self.rows[r]=v;self.piv.append(j);return True
 def add(self,v):return self.add_reduced(self.residual(v))
 def __len__(self):return len(self.piv)

def nullsample(M,u,p,rng):
 A=np.einsum('eij,i->ej',M,u)%p; d=A.shape[1];B=Basis(d,p)
 for row in A:
  B.add(row)
  if len(B)==d:return None
 v=rng.integers(p,size=d,dtype=np.int64);v[B.piv]=0
 v[B.piv]=-(B.rows[:len(B)]@v)%p
 return v if np.any(v) else None

def core(d,K,lam,p,keep):
 s=d+1;n=len(keep);idx={v:i for i,v in enumerate(keep)}
 A=np.zeros((2*K*(d-1),2*s*n),np.int64);row=0
 for l in range(K):
  for side in (0,1):
   for j in range(d):
    if j==l:continue
    v=j*d+l if side==0 else l*d+j
    for i in range(s):
     A[row,2*i*n+idx[v]]=2-lam[i,l];A[row,(2*i+1)*n+idx[v]]=lam[i,l]-1
    row+=1
 return A%p

def audit(d,K,p,seed,allblocks):
 rng=np.random.default_rng(seed);s=d+1; m=start(d,K,2*d-3);q,t=divmod(m-d,2*s)
 bs=[q]*(2*s-t)+[q+1]*t;es=[max(0,d*d-K-2*K*b) for b in bs]
 keep=[i*d+j for i in range(d) for j in range(d) if not(i==j and i<K)];n=len(keep);E=np.eye(d,dtype=np.int64)[:K]
 for retry in range(50):
  lam=np.array([rng.choice(np.arange(3,p),K,replace=False) for _ in range(s)])
  A=core(d,K,lam,p,keep);ls=[rng.integers(p,size=(n,e),dtype=np.int64) for e in es]
  C=np.concatenate([A[:,i*n:(i+1)*n]@L%p for i,L in enumerate(ls)],axis=1)
  B=Basis(len(A),p)
  for col in C.T:B.add(col)
  if len(B)==sum(es):break
 else:raise AssertionError('core injection')
 print('CORE',p,d,K,m,'rank',len(B),'target',sum(es),'retry',retry,flush=True)
 # Only new ell>=d blocks, unless --all. Each chosen evaluation is a rank-one
 # vector on the same L zero set; basis checks include complements to marked e_l.
 for idx,(b,ell,L) in enumerate(zip(bs,es,ls)):
  if not allblocks and (ell<d or idx>0):continue
  i=idx//2;shift=[j-i for j in range(s) if j!=i]
  M=np.zeros((ell,d*d),np.int64);M[:,keep]=L.T;M=M.reshape(ell,d,d)
  for restart in range(8):
   V=[Basis(d,p) for _ in range(b)];U=[Basis(d,p) for _ in range(b)]
   Vc=[Basis(d,p) for _ in range(b)];Uc=[Basis(d,p) for _ in range(b)]
   for B in Vc+Uc:
    for e in E:B.add(e)
   R=Basis(n,p);trials=0;ok=True
   for a in range(b):
    for j in range(d):
     h=(a+shift[j])%b; selected=j<2*K
     for trial in range(1000):
      trials+=1;u=rng.integers(p,size=d,dtype=np.int64)
      if not np.any(u):continue
      ur=U[h].residual(u)
      if not np.any(ur):continue
      ucr=Uc[h].residual(u) if not K<=j<2*K else None
      if ucr is not None and not np.any(ucr):continue
      v=nullsample(M,u,p,rng)
      if v is None:continue
      vr=V[a].residual(v)
      if not np.any(vr):continue
      vcr=Vc[a].residual(v) if j>=K else None
      if vcr is not None and not np.any(vcr):continue
      w=np.outer(u,v).reshape(-1)[keep]%p
      assert not np.any(w@L%p)
      wr=R.residual(w) if selected and len(R)<n-ell else None
      if wr is not None and not np.any(wr):continue
      U[h].add_reduced(ur);V[a].add_reduced(vr)
      if ucr is not None:Uc[h].add_reduced(ucr)
      if vcr is not None:Vc[a].add_reduced(vcr)
      if wr is not None:R.add_reduced(wr)
      break
     else:ok=False;break
    if not ok:break
   if ok:
    assert all(len(B)==d for B in U+V+Uc+Vc) and len(R)==n-ell
    print('BLOCK',p,d,K,'idx',idx,'b',b,'ell',ell,'rank',len(R),'basis_checks',4*b,'trials',trials,'restart',restart,flush=True);break
   print('RESTART',p,idx,restart,'at',a,j,'trials',trials,flush=True)
  else:raise AssertionError('edge selection')
if __name__=='__main__':
 import sys
 for p in (11,13):audit(15,6,p,20261207+p,'--all' in sys.argv)
 print('PASS',flush=True)
