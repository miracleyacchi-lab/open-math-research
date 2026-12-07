"""Exact modular checks of distributed prescribed kernels. No floating ranks."""
import numpy as np

def cd(a,b):return (a+b-1)//b

def plan(d,K):
 s=d+1;N=s*d*d;m=cd(N,K)-d
 b,R=divmod(d*d-K,2*K);t=2*s*b-(m-d)
 assert 0<=t<=2*s and b-(t>0)>=s and R+2*K*(t>0)<=d-1 and 2*K<=d
 bs=[b-1]*t+[b]*(2*s-t);es=[d*d-K-2*K*z for z in bs]
 assert sum(bs)==m-d and sum(es)<=2*K*(d-1) and cd(N,m+d)==K
 return m,bs,es

def rref(A,p):
 A=np.array(A,dtype=np.int64,copy=True)%p;h,w=A.shape;r=0;ps=[]
 for j in range(w):
  if r==h:break
  q=np.flatnonzero(A[r:,j])
  if not q.size:continue
  k=r+int(q[0]);A[[r,k]]=A[[k,r]];A[r]=A[r]*pow(int(A[r,j]),-1,p)%p
  z=A[:,j].copy();z[r]=0;A=(A-z[:,None]*A[r])%p
  ps.append(j);r+=1
 return A,ps

def rank(A,p):return len(rref(A,p)[1])
def inv(A,p):
 n=len(A);B,ps=rref(np.concatenate([A,np.eye(n,dtype=np.int64)],axis=1),p)
 return B[:,n:] if ps==list(range(n)) else None

def nullvec(A,p,rng):
 B,ps=rref(A,p);h,w=A.shape
 if len(ps)!=h:return None
 v=rng.integers(p,size=w,dtype=np.int64);v[ps]=0;v[ps]=-(B@v)%p
 return v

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

def audit(d,K,p,seed):
 s=d+1;m,bs,es=plan(d,K);rng=np.random.default_rng(seed)
 keep=[i*d+j for i in range(d) for j in range(d) if not(i==j and i<K)];n=len(keep);E=np.eye(d,dtype=np.int64)[:,:K]
 for attempt in range(100):
  lam=rng.integers(3,p,size=(s,K),dtype=np.int64)
  if any(len(set(row))!=K for row in lam):continue
  A=core(d,K,lam,p,keep);ls=[rng.integers(p,size=(n,e),dtype=np.int64) for e in es]
  C=np.concatenate([A[:,i*n:(i+1)*n]@L%p for i,L in enumerate(ls)],axis=1)
  if rank(C,p)==sum(es):break
 else:raise AssertionError('core images')
 retries=0
 for idx,(b,ell,L) in enumerate(zip(bs,es,ls)):
  i=idx//2;shift=[j-i for j in range(s) if j!=i]
  M=np.zeros((ell,d*d),np.int64);M[:,keep]=L.T;M=M.reshape(ell,d,d)
  for retry in range(200):
   U=rng.integers(p,size=(b,d,d),dtype=np.int64);V=np.zeros_like(U);ok=True
   for t in range(b):
    for j in range(d):
     u=U[t,j];v=nullvec(np.einsum('eij,i->ej',M,u)%p,p,rng)
     if v is None or not np.any(v):ok=False;break
     if ell and rank(np.einsum('eij,j->ei',M,v),p)!=ell:ok=False;break
     V[t,j]=v
    if not ok:break
   if not ok:continue
   for t in range(b):
    W=inv(V[t].T,p)
    if W is None or rank((W@E%p)[:K],p)!=K:ok=False;break
   if not ok:continue
   for h in range(b):
    W=inv(np.stack([U[(h-shift[j])%b,j] for j in range(d)],axis=1),p)
    if W is None or rank((W@E%p)[K:2*K],p)!=K:ok=False;break
   if not ok:continue
   W=np.array([np.outer(U[t,j],V[t,j]).reshape(-1)[keep] for t in range(b) for j in range(2*K)],np.int64)%p
   assert len(W)==2*K*b and not np.any(W@L%p)
   if rank(W,p)==n-ell:break
  else:raise AssertionError(('edge rank',d,K,p,idx,ell))
  retries+=retry
 print('DISTRIBUTED_AUDIT',p,'d,K',d,K,'m',m,'residual',sum(es),'core_rows',len(A),'edge_rank_sum',sum(n-e for e in es),'core_retries',attempt,'edge_retries',retries,flush=True)

def block(d,K,b,p,rng,used,keep,lam):
 s=d+1;n=len(keep);E=np.eye(d,dtype=np.int64)[:,:K]
 for attempt in range(100):
  U=rng.integers(p,size=(s,b,d),dtype=np.int64);V=rng.integers(p,size=(s,b,d),dtype=np.int64);du={};dv={};ok=True
  for i in range(s):
   js=[j for j in range(s) if j!=i]
   for t in range(b):
    Q=inv(np.stack([V[j,t]-V[i,(t+j-i)%b] for j in js],axis=1),p)
    if Q is None:ok=False;break
    dv[i,t]=Q@E%p
    Q=inv(np.stack([U[j,(t+i-j)%b]-U[i,(t+i-j)%b] for j in js],axis=1),p)
    if Q is None:ok=False;break
    du[i,t]=Q@E%p
   if not ok:break
  if ok:break
 else:raise AssertionError('basis')
 tau=[]
 for i in range(s):
  vals=np.array([x for x in range(p) if x not in used[i]],np.int64)
  z=rng.choice(vals,size=b,replace=False);tau.append(z);used[i].update(z.tolist())
 J=np.zeros((2*K*b,2*s*n),np.int64)
 def flat(u,v):return np.outer(u,v).reshape(-1)[keep]%p
 for i in range(s):
  js=[j for j in range(s) if j!=i];off=2*i*n;P=J[:,off:off+n];Q=J[:,off+n:off+2*n];li=lam[i]
  for t in range(b):
   for l in range(K):
    z=flat(U[i,t],E[:,l]);y=flat(E[:,l],V[i,t]);c=(t+i)%b
    P[l*b+t]-=(2-li[l])*z;Q[l*b+t]-=(li[l]-1)*z
    P[(K+l)*b+c]-=(2-li[l])*y;Q[(K+l)*b+c]-=(li[l]-1)*y
   for l,j in enumerate(js):
    h=(t+j-i)%b;den=pow(int((tau[i][h]-tau[i][t])%p),-1,p)
    z=flat(U[j,t]-U[i,t],V[j,t]-V[i,h]);c=(h+i)%b
    v=(-dv[i,t][l]*den*(li-tau[i][t]))%p;w=(du[i,h][l]*den*(li-tau[i][h]))%p
    ids=np.arange(K)*b+t;idx=(K+np.arange(K))*b+c
    P[ids]+=((v*(2-tau[i][h]))%p)[:,None]*z;Q[ids]+=((v*(tau[i][h]-1))%p)[:,None]*z
    P[idx]+=((w*(2-tau[i][t]))%p)[:,None]*z;Q[idx]+=((w*(tau[i][t]-1))%p)[:,None]*z
 return J%p,attempt

def actual(d,K,p,seed):
 s=d+1;m,bs,es=plan(d,K);rng=np.random.default_rng(seed)
 keep=[i*d+j for i in range(d) for j in range(d) if not(i==j and i<K)];n=len(keep)
 for trial in range(5):
  lam=rng.integers(3,p,size=(s,K),dtype=np.int64);A=core(d,K,lam,p,keep);out=[A];used=[set() for _ in range(s)];retry=0
  for b in bs:
   J,t=block(d,K,b,p,rng,used,keep,lam);out.append(J);retry+=t
  M=np.concatenate(out);rr=rank(M,p)
  print('ACTUAL_TRIAL',p,d,K,trial,M.shape,rr,'basis_retries',retry,flush=True)
  if rr==2*s*n:break
 else:raise AssertionError('actual full rank not found')
 r=s*(m-d)+K;assert cd(s*m*m,m+d)==r
 print('ACTUAL_PASS',(2*s,m,m),r,p,flush=True)

if __name__=='__main__':
 import sys
 for p in (1009,1013):
  for d,K in ((8,3),(9,3),(10,4)):
   audit(d,K,p,3000+d+p)
  if '--actual' in sys.argv:actual(8,3,p,8000+p)
 print('PASS',flush=True)
