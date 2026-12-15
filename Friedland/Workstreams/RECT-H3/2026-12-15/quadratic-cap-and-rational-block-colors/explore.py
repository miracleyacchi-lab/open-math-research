import numpy as np
from field import rank
P=1009
def params(M,K,d,L,h):
 j=K-d;t=K//j;u=K%j
 lens=[t]*(j-u)+[t+1]*u
 R=sum(max(0,M+h-m*(M-L+h)) for m in lens)
 upper=min(K*L,M*(d+1)+d*h)
 return K*L-R,min(K*L,K*L-R+M),upper,lens
def test(M,K,d,L,h,seed):
 rng=np.random.default_rng(seed);t=rng.choice(np.arange(1,450,dtype=np.int64),M,replace=False)
 inv=np.zeros((M,M),dtype=np.int64)
 for i in range(M):
  for k in range(M):
   if i!=k: inv[i,k]=pow(int((t[k]-t[i])%P),-1,P)
 Y=rng.integers(0,P,(M,K),dtype=np.int64)
 W=rng.integers(0,P,(d,M),dtype=np.int64);W[:,-1]=-W[:,:-1].sum(1)%P
 z=rng.integers(0,P,(M,L),dtype=np.int64);U=np.eye(L,dtype=np.int64)[:h]
 D=W@Y%P
 diagrows=(D[:,None,:,None]*U[None,:,None,:]).reshape(d*h,K*L)%P
 ordrows=(Y[:,:,None]*z[:,None,:]).reshape(M,K*L)%P
 ans=[]
 for typ in (2,3,0):
  v=rng.integers(0,P,M,dtype=np.int64) if typ==0 else np.array([pow(int(i),typ,P) for i in t],dtype=np.int64)
  DD=((v[None,:]-v[:,None])*inv)%P
  # completed derivative; use zero diagonal random, and appropriate derivative for polynomial
  if typ: np.fill_diagonal(DD,typ*np.array([pow(int(i),typ-1,P) for i in t])%P)
  der=((DD[:,None,:]*W[None,:,:]%P)@Y)%P
  dr=(der[:,:,:,None]*z[:,None,None,:]).reshape(M*d,K*L)%P
  a=rank(np.concatenate((dr,diagrows)),P);b=rank(np.concatenate((dr,diagrows,ordrows)),P)
  ans.append((a,b))
 return ans
if __name__=='__main__':
 rng=np.random.default_rng(6401);pool=[]
 for K in range(4,16):
  for d in range(1,K-1):
   for M in range(K,K+d+1):
    for L in range(1,M+1):
     for h in range(L+1):
      der,u,ex,lens=params(M,K,d,L,h)
      if u<ex:pool.append((M,K,d,L,h))
 rng.shuffle(pool)
 counts=[0,0,0,0]
 for k,item in enumerate(pool[:180]):
  der,u,ex,_=params(*item)
  r=test(*item,64100+k)
  assert r[0][0]<=der and r[0][1]<=u,(item,r,der,u)
  counts[0]+=1;counts[1]+=r[1][1]==ex;counts[2]+=r[2][1]==ex;counts[3]+=r[1][1]>u
  print(*item,der,u,ex,*r,flush=True)
 print('PASS',counts,'pool',len(pool),flush=True)
