"""Exact GF rank of shared-chain anchored ordinary transfer, genuine DD rows."""
import numpy as np
from field import rank
from collections import Counter
from itertools import product
P=1009

def setup(M,K,d,L,h,partial=False):
 j=K-d; q,r=divmod(K,j); lengths=[q+1]*r+[q]*(j-r)
 R=[max(0,M+h-m*(M-L+h)) for m in lengths]
 needed=[i for i,(a,m) in enumerate(zip(R,lengths)) if a>m]
 if len(needed)>M-K and not partial:return
 if partial:needed=sorted(needed,key=lambda i:R[i]-lengths[i],reverse=True)[:M-K]
 # Every initially deficient chain gets a true spare anchor. Then greedily allocate remaining.
 alloc=lengths.copy(); dest=[]
 for i in needed:dest.append(i);alloc[i]+=1
 while len(dest)<M-K:
  i=max(range(j),key=lambda i:(int(i not in needed and R[i]>alloc[i]),R[i]-alloc[i]) if partial else R[i]-alloc[i]);dest.append(i);alloc[i]+=1
 free=[max(0,a-b) for a,b in zip(R,alloc)]
 surplus=[max(0,b-a) for a,b in zip(R,alloc)]
 goal=min(K*L,K*L-sum(R)+M)
 if partial:
  A=sum(max(0,a-b) for a,b in zip(R,lengths));B=sum(max(0,b-a) for a,b in zip(R,lengths))
  C=sum(sorted((max(0,a-b-1) for a,b in zip(R,lengths)),reverse=True)[:M-K]);goal=K*L-max(0,max(0,A-(M-K))-min(B,C))
 upper=min(K*L,M*(d+1)+d*h)
 return lengths,R,dest,free,surplus,goal,upper

def run(M,K,d,L,h,seed,partial=False):
 cfg=setup(M,K,d,L,h,partial)
 if cfg is None:return
 lengths,R,dest,free,surplus,goal,upper=cfg
 j=K-d;rng=np.random.default_rng(seed)
 chains=[];start=0
 for m in lengths:chains.append(list(range(start,start+m)));start+=m
 ordinary=[c.copy() for c in chains]; anchors={}
 Y=np.zeros((M,K),dtype=np.int64);Y[:K]=np.eye(K,dtype=np.int64)
 for i,q in enumerate(dest,K):
  k=chains[q][0]; Y[i,k]=1;ordinary[q].append(i);anchors.setdefault(q,(i,k))
 edges=[(u,v) for c in chains for u,v in zip(c,c[1:])]
 W=np.zeros((d,M),dtype=np.int64)
 for k,(u,v) in enumerate(edges):W[k,u]=1;W[k,v]=-1
 WD=W@Y%P
 # exact transfers selecting distinct donor rows and target residual coordinates
 pairs=[];needs=[z if b in anchors else 0 for b,z in enumerate(free)]
 for a,n in enumerate(surplus):
  for i in ordinary[a][:n]:
   b=next((b for b,z in enumerate(needs) if z),None)
   if b is None:break
   needs[b]-=1;pairs.append((i,a,b))
 DY=np.zeros_like(Y)
 for i,a,b in pairs:
  s,k=anchors[b];DY[i,k]+=1;DY[i,chains[a][0] if i>=K else i]-=1
 # For spare donor rows derivative has no first-order contribution; its old chain part vanishes on residual.
 expected_base=K*L-sum(free)
 # All t positive small, pairwise sums nonzero
 t=rng.choice(np.arange(1,450,dtype=np.int64),M,replace=False)
 DW=np.zeros_like(W)
 for row,(u,v) in enumerate(edges):
  for b,(s,k) in anchors.items():
   if k in chains[next(a for a,c in enumerate(chains) if u in c)]:continue
   val=(int(t[u]-t[k])*int(DY[u,k])-int(t[v]-t[k])*int(DY[v,k]))%P
   DW[row,s]=-val*pow(int(t[s]-t[k])%P,-1,P)%P
  DW[row,:K]=(-DY[u]+DY[v]-DW[row,K:]@Y[K:])%P
 assert np.all(DW.sum(1)%P==0)
 assert not np.any((DW@Y+W@DY)%P)
 assert not np.any(((DW*t)@Y+(W*t)@DY)%P)
 def matrix(y,w,z,U):
  D=w@y%P;B=(w*t)@y%P
  # DD=t_i+t_j (completed), exact ordinary+derivative rows
  A=np.concatenate([y[:,None,:],(t[:,None,None]*D[None,:,:]+B[None,:,:])%P],axis=1)
  rows=(A[:,:,:,None]*z[:,None,None,:]).reshape(-1,K*L)%P
  if h:rows=np.concatenate([rows,(D[:,None,:,None]*U[None,:,None,:]).reshape(-1,K*L)%P])
  return rows
 for trial in range(6):
  z=rng.integers(P,size=(M,L),dtype=np.int64);U=np.eye(L,dtype=np.int64)[:h]
  base=rank(matrix(Y,W,z,U),P)
  if base!=expected_base:continue
  ep=int(rng.integers(1,P))
  actual=rank(matrix((Y+ep*DY)%P,(W+ep*DW)%P,z,U),P)
  if actual>=goal:return base,actual,goal,upper,len(pairs),trial+1
 raise RuntimeError((M,K,d,L,h,expected_base,base,actual,goal,upper,pairs))

if __name__=='__main__':
 rng=np.random.default_rng(6301);pool=[]
 for K in range(4,18):
  for d in range(1,K-1):
   for M in range(K+1,min(K+d+2,25)):
    for L in range(1,M+1):
     for h in range(L+1):
      cfg=setup(M,K,d,L,h)
      if cfg is None:continue
      _,R,dest,free,surplus,goal,upper=cfg
      n=min(sum(free),sum(surplus))
      # exact expected theorem and transfer genuinely needed: separate from general lower bound
      if n and M<K+d: pool.append((M,K,d,L,h))
 rng.shuffle(pool);counts=Counter()
 for k,item in enumerate(pool[:200]):
  M,K,d,L,h=item;r=run(*item,6301000+k)
  tags=['all','below G62 width','transfer']
  if h>1:tags+=['multislot']
  if M<2*d:tags+=['below disjoint pair width']
  if r[2]==r[3]:tags+=['expected rank']
  else:tags+=['lower bound only']
  counts.update(tags);print(*item,*r,','.join(tags),flush=True)
 print('PASS',dict(counts), 'pool',len(pool), flush=True)
