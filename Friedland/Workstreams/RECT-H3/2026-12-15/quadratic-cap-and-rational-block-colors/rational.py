import numpy as np
from field import rank
P=1009

def setup(M,K,d,L,h):
 q,r=divmod(K,d);ms=np.array([q+1]*r+[q]*(d-r),dtype=int)
 q,r=divmod(M,L);ks=np.array([q+1]*r+[q]*(L-r),dtype=int)
 # use balanced labels and both placements of larger color counts
 for k in (ks,ks[::-1].copy()):
  m=ms;chi=(np.arange(L)<h).astype(int)
  c=np.maximum(0,m[:,None]-k[None,:]-chi[None,:])
  need=c.sum(0);rem=k-need
  if np.min(rem)<0:continue
  a=c.copy();needrow=np.maximum(0,m-a.sum(1))
  if needrow.sum()>rem.sum():continue
  for i in range(d):
   for s in range(L):
    n=min(rem[s],needrow[i]);a[i,s]+=n;rem[s]-=n;needrow[i]-=n
  a[0,:]+=rem
  assert np.all(a.sum(0)==k) and np.all(a.sum(1)>=m)
  return m,k,a
 return None

def run(M,K,d,L,h,seed,allocation=None):
 rng=np.random.default_rng(seed)
 if allocation is None:allocation=setup(M,K,d,L,h)
 if allocation is None:return
 ms,ks,a=allocation[:3]
 ds=np.ones(len(ms),dtype=int) if len(allocation)==3 else np.array(allocation[3])
 assert sum(ds)==d and all(x==1 or x==m-1 for x,m in zip(ds,ms))
 assert sum(ms)==K and min(ms)>=2 and sum(ks)==M and np.all(a.sum(0)==ks) and np.all(a.sum(1)>=ms)
 t=rng.choice(np.arange(1,450,dtype=np.int64),M,replace=False)
 # M poles distinct from t, all actual evaluations of one rational function
 poles=rng.choice(np.arange(450,1009,dtype=np.int64),M,replace=False)
 C=np.array([[pow(int((x-p)%P),-1,P) for p in poles] for x in t],dtype=np.int64)
 Y=np.zeros((M,K),dtype=np.int64);W=np.zeros((d,M),dtype=np.int64);Z=np.zeros((M,L),dtype=np.int64)
 start=0;extra=K;wstart=0
 for i,m in enumerate(ms):
  coords=list(range(start,start+m));unplaced=coords.copy()
  if ds[i]==1:
   W[wstart,coords[:-1]]=1;W[wstart,coords[-1]]=-(m-1)
  else:
   for q in range(m-1):W[wstart+q,coords[q]]=1;W[wstart+q,coords[-1]]=-1
  wstart+=ds[i]
  Y[coords,coords]=1
  for s in range(L):
   for k in range(a[i,s]):
    if unplaced:
     idx=unplaced.pop(0)
    else:
     idx=extra;extra+=1;Y[idx,coords]=rng.integers(0,P,len(coords))
    Z[idx,s]=1
  start+=m
 assert extra==M and np.all(W.sum(1)%P==0)
 D=W@Y%P;U=np.eye(L,dtype=np.int64)[:h]
 exp=int(np.minimum(ms[:,None],ds[:,None]*(ks[None,:]+(np.arange(L)<h)[None,:])+a).sum())
 for trial in range(5):
  lam=rng.integers(1,P,M,dtype=np.int64)
  # DD of sum lam/(T-p), including its true derivative on diagonal
  DD=-(C*lam)@C.T%P
  B=((DD[:,None,:]*W[None,:,:]%P)@Y)%P
  A=np.concatenate([Y[:,None,:],B],1)
  mat=(A[:,:,:,None]*Z[:,None,None,:]).reshape(-1,K*L)%P
  aug=(D[:,None,:,None]*U[None,:,None,:]).reshape(d*h,K*L)%P
  r=rank(np.concatenate([mat,aug]),P)
  if r==exp:return r,exp,trial+1
 raise RuntimeError((M,K,d,L,h,r,exp))
if __name__=='__main__':
 from explore import params
 rng=np.random.default_rng(6402);pool=[]
 for K in range(4,19):
  for d in range(1,K//2+1):
   for M in range(K,K+d+1):
    for L in range(1,M+1):
     for h in range(L+1):
      dr,qu,ex,_=params(M,K,d,L,h)
      if qu>=ex:continue
      cfg=setup(M,K,d,L,h)
      if cfg is not None:
       pool.append((M,K,d,L,h))
 rng.shuffle(pool)
 for z,item in enumerate(pool[:100]):
  r=run(*item,640200+z);assert r[0]==item[1]*item[3]
  print(*item,*r,flush=True)
 print('PASS rational clipping full ambient',min(100,len(pool)),'pool',len(pool),flush=True)
 # arbitrary allocations, not necessarily saturating; test exact block rank formula
 for z in range(60):
  K=int(rng.integers(4,18));d=int(rng.integers(1,K//2+1));M=int(rng.integers(K,K+d+4));L=int(rng.integers(1,M+1));h=int(rng.integers(L+1))
  ms=np.full(d,2,dtype=int)
  for k in range(K-2*d):ms[rng.integers(d)]+=1
  a=np.zeros((d,L),dtype=int)
  for i,m in enumerate(ms):
   for _ in range(m):a[i,rng.integers(L)]+=1
  for _ in range(M-K):a[rng.integers(d),rng.integers(L)]+=1
  r=run(M,K,d,L,h,640300+z,(ms,a.sum(0),a));print('general',M,K,d,L,h,*r,flush=True)
 print('PASS arbitrary block allocations 60',flush=True)
