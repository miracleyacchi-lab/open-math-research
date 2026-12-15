"""Exact finite-field replay for arbitrary fixed ambient/coefficient diagnostics.
Matrices use color-major tensor coordinates. No floating point rank."""
import numpy as np
from collections import deque, Counter
from field import rank
P=1009
def plan(M,K,d,a,h,k=None):
 L=len(a);cap0=[K-x for x in a]
 if k is None:
  k=[0]*L
  for _ in range(M):
   g=[max(0,min(d+1,cap0[c]-h[c]-(d+1)*k[c])) for c in range(L)]
   c=max(range(L),key=lambda c:g[c]);k[c]+=1
 r=[cap0[c]-(d+1)*k[c]-h[c] for c in range(L)]
 N=L+2;src=L;sink=L+1
 cap=[[0]*N for _ in range(N)]
 donors=[c for c in range(L) if r[c]<0 and k[c]]
 rec=[c for c in range(L) if r[c]>0 and k[c]]
 for i in donors:cap[src][i]=min(-r[i],k[i])
 for j in rec:cap[j][sink]=min(r[j],(d-1)*k[j])
 for i in donors:
  for j in rec:cap[i][j]=k[j]
 res=[row.copy() for row in cap];f=0
 while True:
  prev=[-1]*N;prev[src]=src;Q=deque([src])
  while Q and prev[sink]<0:
   i=Q.popleft()
   for j in range(N):
    if prev[j]<0 and res[i][j]>0:prev[j]=i;Q.append(j)
  if prev[sink]<0:break
  n=10**9;j=sink
  while j!=src:i=prev[j];n=min(n,res[i][j]);j=i
  j=sink
  while j!=src:i=prev[j];res[i][j]-=n;res[j][i]+=n;j=i
  f+=n
 ids=[];j=0
 for x in k:ids.append(list(range(j,j+x)));j+=x
 assert j==M
 pairs=[];used=[0]*L;load=[0]*L
 for j in rec:
  for i in donors:
   cnt=cap[i][j]-res[i][j]
   for _ in range(cnt):
    p=ids[i][used[i]];used[i]+=1
    q=ids[j][load[j]%k[j]];load[j]+=1;pairs.append((p,q,i,j))
 assert len(pairs)==f and max(Counter(q for p,q,i,j in pairs).values(),default=0)<=d-1
 assert len(set(p for p,q,i,j in pairs))==f and len(set((i,q) for p,q,i,j in pairs))==f
 base=sum(min(K,a[c]+h[c]+(d+1)*k[c]) for c in range(L))
 return k,ids,pairs,base,base+f,min(K*L,sum(a)+sum(h)+M*(d+1))

def make_diag(rng,dims,n,tail):
 # Random row spaces in every color, with optionally nontrivial higher-color tails.
 L=len(dims);orig=[];graded=[]
 for c,m in enumerate(dims):
  if not m:continue
  while True:
   v=rng.integers(P,size=(m,n),dtype=np.int64)
   if rank(v,P)==m:break
  b=np.zeros((m,L,n),dtype=np.int64);b[:,c,:]=v
  graded.append(b.copy())
  if tail and c+1<L:b[:,c+1:,:]=rng.integers(P,size=(m,L-c-1,n),dtype=np.int64)
  orig.append(b)
 return (np.concatenate(orig) if orig else np.zeros((0,L,n),dtype=np.int64),
         np.concatenate(graded) if graded else np.zeros((0,L,n),dtype=np.int64))

def trial(M,K,d,a,h,seed,k=None,p_eval=None):
 L=len(a);p_eval=M if p_eval is None else p_eval;k,ids,pairs,base,target,upper=plan(p_eval,K,d,a,h,k)
 rng=np.random.default_rng(seed);fixed,fixed0=make_diag(rng,a,K,True);aux,aux0=make_diag(rng,h,d,True)
 threshold=8 if d==2 else (11 if d==3 else d*d)
 if min(K-n for n in a)>=threshold and k==plan(p_eval,K,d,a,h)[0]:
  assert target==upper,(M,K,d,a,h,k,target,upper)
 for attempt in range(4):
  Y=rng.integers(P,size=(M,K),dtype=np.int64)
  W=rng.integers(P,size=(d,M),dtype=np.int64);W[:,-1]=-W[:,:-1].sum(1)%P
  t=rng.choice(np.arange(1,450),M,replace=False)
  for p,q,i,j in pairs:t[p]=t[q]
  poles=rng.choice(np.arange(450,1009),M,replace=False)
  C=np.array([[pow(int((x-y)%P),-1,P) for y in poles] for x in t],dtype=np.int64)
  lam=rng.integers(1,P,M,dtype=np.int64)
  DD=-(C*lam)@C.T%P
  D=W@Y%P;B=((DD[:,None,:]*W[None,:,:]%P)@Y)%P
  Z=np.zeros((M,L),dtype=np.int64)
  for c,inds in enumerate(ids):Z[inds,c]=1
  for p,q,i,j in pairs:Z[p,j]=1;assert np.array_equal(B[p],B[q])
  A=np.concatenate([Y[:,None,:],B],1)
  def measured(z,fx,ux):
   mat=(z[:,None,:,None]*A[:,:,None,:]).reshape(-1,K*L)%P
   v=(ux@D%P).reshape(-1,K*L)
   return rank(np.concatenate([mat,fx.reshape(-1,K*L),v]),P)
  at0=measured(Z,fixed0,aux0)
  if at0!=target:continue
  # Original (non-graded) fixed spaces: scale z in inverse orbit, with nonzero t.
  # Test several values rather than infer a characteristic-zero proof from samples.
  best=0
  for tau in (1,2,3):
   weights=np.array([pow(tau,-c,P) for c in range(L)],dtype=np.int64)
   best=max(best,measured(Z*weights%P,fixed,aux))
   if best>=target:return base,target,upper,len(pairs),at0,best
 raise AssertionError((M,K,d,a,h,k,base,target,upper,at0,best))

if __name__=='__main__':
 rng=np.random.default_rng(68001);cnt=Counter()
 # selected mixed regimes, random arbitrary profiles, and arbitrary nonoptimal colors
 for j in range(210):
  d=int(rng.integers(2,7));K=int(rng.integers(d+2,31));M=K+int(rng.integers(0,4))
  L=int(rng.integers(2,min(M,16)+1))
  a=list(map(int,rng.integers(0,K+1,size=L)))
  h=list(map(int,rng.integers(0,d+1,size=L)))
  if j%3==0:
   a=list(map(int,rng.integers(0,min(K,5)+1,size=L)))
  if j%3==1:
   threshold=8 if d==2 else (11 if d==3 else d*d)
   K=max(K,threshold);M=K+int(rng.integers(0,4))
   L=min(M,L)
   a=list(map(int,rng.integers(0,K-threshold+1,size=L)))
  k=None
  if j%3==2:k=list(map(int,np.bincount(rng.integers(0,L,size=M),minlength=L)))
  b,t,u,f,at0,orig=trial(M,K,d,a,h,68100+j,k)
  cnt['cases']+=1;cnt['transfer']+=f>0;cnt['full_expected_bound']+=t==u;cnt['nongraded_strict_gain']+=orig>t
  print(j,M,K,d,L,a,h,b,t,u,f,at0,orig,flush=True)
 print('PASS',dict(cnt),flush=True)
