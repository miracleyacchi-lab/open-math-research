import numpy as np
from collections import deque,Counter
from field import rank
P=1009
def color_counts(M,K,d,L,h):
 chi=[int(c<h) for c in range(L)]
 caps=[K-d*x for x in chi]
 k=[0]*L
 # Concave integer resource allocation by marginal gain.
 for i in range(M):
  g=[max(0,min(d+1,cap-(d+1)*kc)) for cap,kc in zip(caps,k)]
  c=max(range(L),key=lambda c:g[c])
  k[c]+=1
 return k,chi

def flowplan(M,K,d,L,h,k=None):
 if k is None:k,chi=color_counts(M,K,d,L,h)
 else:chi=[int(c<h) for c in range(L)]
 r=[K-(d+1)*ki-d*x for ki,x in zip(k,chi)]
 donors=[i for i in range(L) if r[i]<0 and k[i]]
 rec=[i for i in range(L) if r[i]>0 and k[i]]
 # Integral max flow: donors->receiver has capacity k_receiver; recipient
 # total limited by (d-1)*k_receiver. Each class has <=d members.
 N=2+L;src=L;sink=L+1
 cap=[[0]*N for i in range(N)]
 for a in donors:cap[src][a]=min(-r[a],k[a])
 for b in rec:cap[b][sink]=min(r[b],(d-1)*k[b])
 for a in donors:
  for b in rec:cap[a][b]=k[b]
 res=[row.copy() for row in cap];f=0
 while True:
  prev=[-1]*N;prev[src]=src;Q=deque([src])
  while Q and prev[sink]<0:
   a=Q.popleft()
   for b in range(N):
    if prev[b]<0 and res[a][b]>0:prev[b]=a;Q.append(b)
  if prev[sink]<0:break
  n=10**9;b=sink
  while b!=src:a=prev[b];n=min(n,res[a][b]);b=a
  b=sink
  while b!=src:a=prev[b];res[a][b]-=n;res[b][a]+=n;b=a
  f+=n
 ids=[];j=0
 for x in k:ids.append(list(range(j,j+x)));j+=x
 pairs=[];used=[0]*L;load=[0]*L
 for b in rec:
  for a in donors:
   cnt=cap[a][b]-res[a][b]
   for x in range(cnt):
    p=ids[a][used[a]];used[a]+=1
    q=ids[b][load[b]%k[b]];load[b]+=1;pairs.append((p,q,a,b))
 assert len(pairs)==f
 assert max(Counter(q for p,q,a,b in pairs).values(),default=0)<=d-1
 assert len(set(p for p,q,a,b in pairs))==f
 assert len(set((a,q) for p,q,a,b in pairs))==f
 base=sum(min(K,(d+1)*ki+d*x) for ki,x in zip(k,chi))
 return ids,pairs,base,base+f,min(K*L,M*(d+1)+d*h)

def g65(M,K,d,L,h):
 j=min(d,K-d)
 q,s=divmod(K,j);A=L-1;B=M+h
 def cost(m):return max(0,A*m-B*(1 if K>=2*d else m-1))
 return K*L-max(0,(j-s)*cost(q)+s*cost(q+1)-(M-K))

def trial(M,K,d,L,h,seed,k=None):
 ids,pairs,base,target,upper=flowplan(M,K,d,L,h,k)
 rng=np.random.default_rng(seed)
 for attempt in range(4):
  Y=rng.integers(P,size=(M,K),dtype=np.int64)
  W=rng.integers(P,size=(d,M),dtype=np.int64);W[:,-1]=-W[:,:-1].sum(1)%P
  t=rng.choice(np.arange(1,450),M,replace=False)
  for p,q,a,b in pairs:t[p]=t[q]
  poles=rng.choice(np.arange(450,1009),M,replace=False)
  C=np.array([[pow(int((x-y)%P),-1,P) for y in poles] for x in t],dtype=np.int64)
  lam=rng.integers(1,P,M,dtype=np.int64)
  DD=-(C*lam)@C.T%P
  D=W@Y%P;B=((DD[:,None,:]*W[None,:,:]%P)@Y)%P
  Q=np.eye(L,dtype=np.int64);U=Q[:h];Z=np.zeros((M,L),dtype=np.int64)
  for c,inds in enumerate(ids):Z[inds]=Q[c]
  for p,q,a,b in pairs:Z[p,b]=1;assert np.array_equal(B[p],B[q])
  A=np.concatenate([Y[:,None,:],B],1)
  mat=(A[:,:,:,None]*Z[:,None,None,:]).reshape(-1,K*L)%P
  aug=(D[:,None,:,None]*U[None,:,None,:]).reshape(d*h,K*L)%P
  rr=rank(np.concatenate([mat,aug]),P)
  if rr==target:return rr,base,target,upper,len(pairs),attempt+1
 return rr,base,target,upper,len(pairs),4
if __name__=='__main__':
 rng=np.random.default_rng(66001);c=Counter();pool=[]
 for K in range(4,29):
  for d in range(2,K-1):
   for M in range(K,K+4):
    for L in range(2,min(M,18)+1):
     for h in range(L+1):
      k,chi=color_counts(M,K,d,L,h)
      R=[K-(d+1)*ki-d*x for ki,x in zip(k,chi)]
      base=sum(min(K,(d+1)*ki+d*x) for ki,x in zip(k,chi))
      upper=min(K*L,M*(d+1)+d*h)
      if base<upper:
       ids,pairs,b,t,u=flowplan(M,K,d,L,h,k)
       if pairs:pool.append((M,K,d,L,h,b,t,u,g65(M,K,d,L,h),len(pairs)))
 rng.shuffle(pool)
 groups={'full':[], 'partial':[], 'beats65':[], 'multi':[]}
 for M,K,d,L,h,b,t,u,old,f in pool:
  if t==u and len(groups['full'])<70:groups['full'].append((M,K,d,L,h))
  if t<u and len(groups['partial'])<70:groups['partial'].append((M,K,d,L,h))
  if t>old and len(groups['beats65'])<70:groups['beats65'].append((M,K,d,L,h))
  ids,pairs,*_=flowplan(M,K,d,L,h)
  if max(Counter(q for p,q,a,b in pairs).values(),default=0)>1 and len(groups['multi'])<35:groups['multi'].append((M,K,d,L,h))
  if all(len(groups[x])>=(35 if x=='multi' else 70) for x in groups):break
 seen=set()
 for typ,items in groups.items():
  for data in items:
   if data in seen:continue
   seen.add(data);res=trial(*data,66000+len(seen));r0,b,t,u,f,a=res
   assert r0==t,(data,res)
   c[typ]+=1;c['total']+=1;c['expected']+=t==u;c['beats65_actual']+=t>g65(*data)
   print(typ,*data,*res,flush=True)
 # arbitrary non-optimal colors check (including zero colors, empty donor ordinary base).
 for j in range(100):
  K=int(rng.integers(4,22));d=int(rng.integers(2,K-1));M=K+int(rng.integers(0,9));L=int(rng.integers(1,M+1));h=int(rng.integers(L+1))
  k=list(np.bincount(rng.integers(L,size=M),minlength=L));res=trial(M,K,d,L,h,67000+j,k)
  assert res[0]==res[2],(M,K,d,L,h,k,res)
  c['arbitrary']+=1
  print('arbitrary',M,K,d,L,h,k,*res,flush=True)
 print('PASS',dict(c),'pool',len(pool),flush=True)
