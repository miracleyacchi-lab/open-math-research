import numpy as np
from field import rank
from collections import Counter
P=1009

def trial(M,ms,ds,L,h,ns,seed):
 rng=np.random.default_rng(seed);K=sum(ms);d=sum(ds);W=np.zeros((d,M),dtype=np.int64);Y=np.zeros((M,K),dtype=np.int64)
 Y[:K]=np.eye(K,dtype=np.int64);start=wr=0;extra=K
 owner=[];ownerextra=[]
 for b,(m,db,n) in enumerate(zip(ms,ds,ns)):
  coords=list(range(start,start+m));owner.extend([b]*m)
  if db==1:
   W[wr,coords[:-1]]=1;W[wr,coords[-1]]=-(m-1)
  else:
   for q in range(db):W[wr+q,coords[q]]=1;W[wr+q,coords[-1]]=-1
  for i in range(n-m):
   Y[extra,coords]=rng.integers(0,P,m);extra+=1;ownerextra.append(b)
  start+=m;wr+=db
 assert extra==M and np.all(W.sum(1)%P==0)
 t=rng.choice(np.arange(1,450,dtype=np.int64),M,replace=False)
 p=rng.choice(np.arange(450,1009,dtype=np.int64),M,replace=False)
 C=np.array([[pow(int((x-a)%P),-1,P) for a in p] for x in t],dtype=np.int64)
 D=W@Y%P;U=np.eye(L,dtype=np.int64)[:h]
 expected=sum(min(m*L,db*(M+h)+n) for m,db,n in zip(ms,ds,ns))
 for z in range(5):
  lam=rng.integers(1,P,M,dtype=np.int64);DD=-(C*lam)@C.T%P
  B=((DD[:,None,:]*W[None,:,:]%P)@Y)%P
  Z=rng.integers(P,size=(M,L),dtype=np.int64)
  A=np.concatenate([Y[:,None,:],B],1)
  mat=(A[:,:,:,None]*Z[:,None,None,:]).reshape(-1,K*L)%P
  aug=(D[:,None,:,None]*U[None,None,:,:]).reshape(d*h,K*L)%P if False else (D[:,None,:,None]*U[None,:,None,:]).reshape(d*h,K*L)%P
  r=rank(np.concatenate([mat,aug]),P)
  if r==expected:return r,expected,z+1
 return r,expected,5

def exact_simple(m,M,L,h,n):
 C=m*L-h;F=(L-h)*(m//2)+h*((m-1)//2)
 return h+min(C,M+min(n,F))

def parity_need(m,M,L,h,n):
 return min(m*L,M+h+n)-exact_simple(m,M,L,h,n)

if __name__=='__main__':
 rng=np.random.default_rng(6501);counts=Counter()
 # Simple-block parity cases beyond previous pure colors, all except stated exceptions.
 pool=[]
 for m in range(3,17):
  for M in range(m,min(m+12,30)):
   for n in range(m,M+1):
    for L in range(1,M+1):
     for h in range(L+1):
      q=parity_need(m,M,L,h,n)
      if q>0 and n-m>=q:pool.append((m,M,n,L,h,q))
 rng.shuffle(pool)
 for i,(m,M,n,L,h,q) in enumerate(pool[:100]):
  # test one block with n ordinary labels; other M-n labels can have Y=0 (not an actual full assignment here),
  # so use a second two-dimensional block to carry remaining labels if >=2; otherwise standalone n=M only.
  if M!=n and M-n<2:continue
  ms=[m] if M==n else [m,2];ds=[1] if M==n else [1,1];ns=[n] if M==n else [n,M-n]
  if sum(ms)>M:continue
  r=trial(M,ms,ds,L,h,ns,65010+i)
  assert r[0]==r[1],(m,M,n,L,h,q,r);counts['parity repaired']+=1
  print('parity',M,ms,ds,L,h,ns,q,*r,flush=True)
 # mixed blocks and independently generic evaluations
 for i in range(120):
  B=int(rng.integers(2,6));ms=list(map(int,rng.integers(2,7,B)));ds=[1 if rng.integers(2) else m-1 for m in ms]
  K=sum(ms);M=int(rng.integers(K,K+10));L=int(rng.integers(1,M+1));h=int(rng.integers(L+1));ns=ms.copy()
  for j in range(M-K):ns[int(rng.integers(B))]+=1
  r=trial(M,ms,ds,L,h,ns,65100+i);assert r[0]==r[1],(M,ms,ds,L,h,ns,r)
  counts['mixed']+=1
  print('mixed',M,ms,ds,L,h,ns,*r,flush=True)
 # hyperplane-only block, including exact cases outside simple color bound
 for i in range(60):
  m=int(rng.integers(3,13));M=int(rng.integers(m,m+8));L=int(rng.integers(1,M+1));h=int(rng.integers(L+1))
  # one hyperplane group, n=M includes all ordinary labels
  r=trial(M,[m],[m-1],L,h,[M],65300+i);assert r[0]==r[1],(M,m,L,h,r)
  counts['hyperplane']+=1
  print('hyperplane',M,m,L,h,*r,flush=True)
 print('PASS',dict(counts),flush=True)
