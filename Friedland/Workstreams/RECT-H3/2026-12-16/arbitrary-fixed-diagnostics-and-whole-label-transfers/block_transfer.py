"""Generic distinct-slope whole-label transfer, exact GF(1009) replays."""
import numpy as np
from collections import Counter
from check import P, make_diag
from field import rank
def trial(M,K,d,k,a,h,moves,seed):
 L=len(k);assert sum(k)==M
 incoming={}
 for i,j in moves:
  assert a[i]==0 and (d+1)*k[i]+h[i]>K
  incoming.setdefault(j,[]).append(i)
 assert len(set(i for i,j in moves))==len(moves)
 for j,ds in incoming.items():
  assert K>= (d+1)*(k[j]+len(ds))+h[j]
  assert a[j]+(d+1)*k[j]+h[j]<K
 base=sum(min(K,x+(d+1)*ki+y) for ki,x,y in zip(k,a,h))
 want=base+sum(min(K-a[j]-(d+1)*k[j]-h[j],sum(min(d+1,(d+1)*k[i]+h[i]-K) for i in ds)) for j,ds in incoming.items())
 rng=np.random.default_rng(seed)
 fixed,_=make_diag(rng,a,K,False);aux,_=make_diag(rng,h,d,False)
 for attempt in range(4):
  Y=rng.integers(P,size=(M,K),dtype=np.int64)
  W=rng.integers(P,size=(d,M),dtype=np.int64);W[:,-1]=-W[:,:-1].sum(1)%P
  t=rng.choice(np.arange(1,450),M,replace=False)
  poles=rng.choice(np.arange(450,1009),M,replace=False)
  C=np.array([[pow(int((x-y)%P),-1,P) for y in poles] for x in t],dtype=np.int64)
  lam=rng.integers(1,P,M,dtype=np.int64)
  DD=-(C*lam)@C.T%P
  D=W@Y%P;B=((DD[:,None,:]*W[None,:,:]%P)@Y)%P
  A=np.concatenate([Y[:,None,:],B],1)
  Z=np.zeros((M,L),dtype=np.int64)
  off=0;starts=[]
  for c,kc in enumerate(k):
   starts.append(off);Z[off:off+kc,c]=1;off+=kc
  for i,j in moves:Z[starts[i],j]=1
  mat=(Z[:,None,:,None]*A[:,:,None,:]).reshape(-1,K*L)%P
  rr=rank(np.concatenate([mat,fixed.reshape(-1,K*L),(aux@D%P).reshape(-1,K*L)]),P)
  if rr==want:return base,want,rr
 raise AssertionError((M,K,d,k,a,h,moves,base,want,rr))
if __name__=='__main__':
 rng=np.random.default_rng(68002);cnt=Counter();j=0
 while j<90:
  d=int(rng.integers(2,7));K=int(rng.integers(d+3,34))
  m=int(rng.integers(1,4));L=m+2
  k=[0]*L;a=[0]*L;h=list(map(int,rng.integers(0,d+1,size=L)))
  for i in range(m):k[i]=(K-h[i])//(d+1)+1
  ki=int(rng.integers(0,3));k[m]=ki
  if K<(d+1)*(ki+m)+h[m]:continue
  rmax=K-(d+1)*ki-h[m]
  if rmax<=0:continue
  u=int(rng.integers(1,min(d*m,rmax)+1));a[m]=rmax-u
  M=max(K,sum(k))+int(rng.integers(0,3));k[m+1]=M-sum(k)
  a[m+1]=int(rng.integers(0,K+1))
  z=trial(M,K,d,k,a,h,[(i,m) for i in range(m)],68200+j)
  cnt['cases']+=1;cnt['empty_recipient']+=ki==0;cnt['multi_donor']+=m>1
  print(j,M,K,d,k,a,h,z,flush=True);j+=1
 print('PASS',dict(cnt),flush=True)
