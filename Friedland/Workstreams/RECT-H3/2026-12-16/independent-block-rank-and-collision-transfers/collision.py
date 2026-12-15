import numpy as np
from collections import Counter
from field import rank
P=1009
def data(K,d,L,h):
 M=K;q,r=divmod(K,d);ms=[q]*(d-r)+[q+1]*r
 if min(ms)<2:return
 rr=[m*L-(M+h)-m for m in ms]
 supply=[min(m,max(0,-R)) for m,R in zip(ms,rr)]
 demand=[min(m,max(0,R)) for m,R in zip(ms,rr)]
 if not min(sum(supply),sum(demand)):return
 start=0;blocks=[]
 for m in ms:blocks.append(list(range(start,start+m)));start+=m
 donors=[i for b,s in zip(blocks,supply) for i in b[:s]]
 targets=[i for b,s in zip(blocks,demand) for i in b[:s]]
 pairs=list(zip(donors,targets))
 base=sum(min(m*L,M+h+m) for m in ms)
 upper=min(K*L,M*(d+1)+d*h)
 return ms,blocks,pairs,base,upper

def run(K,d,L,h,seed):
 cfg=data(K,d,L,h)
 if cfg is None:return
 ms,blocks,pairs,base,upper=cfg
 rng=np.random.default_rng(seed);M=K;W=np.zeros((d,M),dtype=np.int64);Y=np.eye(M,dtype=np.int64);U=np.eye(L,dtype=np.int64)[:h]
 for b,ids in enumerate(blocks):W[b,ids[:-1]]=1;W[b,ids[-1]]=-(len(ids)-1)
 t=rng.choice(np.arange(1,450,dtype=np.int64),M,replace=False)
 for p,k in pairs:t[p]=t[k]
 poles=rng.choice(np.arange(450,1009,dtype=np.int64),M,replace=False)
 C=np.array([[pow(int((x-p)%P),-1,P) for p in poles] for x in t],dtype=np.int64)
 Z=rng.integers(P,size=(M,L),dtype=np.int64);lam=rng.integers(1,P,M,dtype=np.int64)
 DD=-(C*lam)@C.T%P
 D=W@Y%P
 der=((DD[:,None,:]*W[None,:,:]%P)@Y)%P
 def matrix(y,w,dd=DD):
  a=np.concatenate([y[:,None,:],((dd[:,None,:]*w[None,:,:]%P)@y)%P],axis=1)
  rows=(a[:,:,:,None]*Z[:,None,None,:]).reshape(-1,K*L)%P
  aug=((w@y%P)[:,None,:,None]*U[None,:,None,:]).reshape(d*h,K*L)%P
  return np.concatenate([rows,aug])
 # row-oriented Y, W: G acting on columns of labels in abstract model, transposed in Y
 ep=int(rng.integers(1,P));Yp=Y.copy();Wp=W.copy()
 for p,k in pairs:
  Yp[p]=((1-ep)*Y[p]+ep*Y[k])%P
  # W' = W G^{-T}; disjoint pairs
  Wp[:,p]=W[:,p]*pow((1-ep)%P,-1,P)%P
  Wp[:,k]=(W[:,k]-ep*Wp[:,p])%P
 assert np.all(Wp.sum(1)%P==0)
 assert np.all(Wp@Yp%P==D)
 assert np.all(((DD[:,None,:]*Wp[None,:,:]%P)@Yp)%P==der)
 r0=rank(matrix(Y,W),P);r1=rank(matrix(Yp,Wp),P)
 return r0,r1,base,upper,len(pairs)
if __name__=='__main__':
 rng=np.random.default_rng(6503);pool=[]
 for K in range(6,21):
  for d in range(2,K//2+1):
   for L in range(2,K+1):
    for h in range(L+1):
     cfg=data(K,d,L,h)
     if cfg is not None and cfg[-1]>cfg[-2]:pool.append((K,d,L,h))
 rng.shuffle(pool);c=Counter()
 for i,item in enumerate(pool[:120]):
  r=run(*item,65500+i);r0,r1,base,upper,n=r
  c['all']+=1
  if r0==base:c['base retained']+=1
  if r1>r0:c['increased actual rank']+=1
  if r1>=min(upper,base+n):c['full planned gain']+=1
  if r1==upper:c['expected']+=1
  print(*item,*r,flush=True)
 print('COUNTS',dict(c),'pool',len(pool),flush=True)
