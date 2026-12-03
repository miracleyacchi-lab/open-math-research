import random
import numpy as np
from scipy.optimize import linear_sum_assignment

def audit(n, w):
 m=n+1;R=(n-2)*m;N=2*n
 T=np.full((N,N),-10**11,dtype=np.int64);S=np.zeros((N,N),dtype=np.int64)
 for p in range(n):
  ep=sorted(i+m*j for j in range(m) for i in range(m) if i!=j and i!=p and j!=p)
  lookup={e:k for k,e in enumerate(ep)}
  base=sum(w[l]*ep[l] for l in range(R))
  for b in range(2):
   H=ep[R+b]
   for rr in range(N):
    i=rr%n
    e=(i+m*n) if rr<n else (n+m*i)
    idx=lookup.get(e)
    if idx is None:continue
    col=2*p+b
    if idx>=R:
     if idx==R+b:T[rr,col]=0;S[rr,col]=1
    else:
     new=ep[:idx]+ep[idx+1:R]+[H]
     T[rr,col]=sum(w[k]*new[k] for k in range(R))-base
     S[rr,col]=(-1)**(R-idx)
 cost=T.max()-T
 row,perm=linear_sum_assignment(cost)
 v=np.zeros(N,dtype=np.int64)
 for _ in range(N+2):
  old=v.copy()
  for i,p in enumerate(perm):
   for j in range(N):
    if T[i,j]<-1e10:continue
    z=int(v[p]+T[i,j]-T[i,p])
    if z>v[j]:v[j]=z
  if np.array_equal(v,old):break
 else:raise Exception('positive cycle?')
 u=np.array([T[i,perm[i]]-v[perm[i]] for i in range(N)])
 assert (T<=u[:,None]+v[None,:]).all()
 tight=(T==u[:,None]+v[None,:])
 M=np.where(tight,S,0).astype('int64')%1009
 rr=0
 for j in range(N):
  nz=np.flatnonzero(M[rr:,j]);
  if not len(nz):continue
  k=rr+int(nz[0]);M[[rr,k]]=M[[k,rr]]
  inv=pow(int(M[rr,j]),-1,1009)
  M[rr,j:]=M[rr,j:]*inv%1009
  for i in range(rr+1,N):
   z=M[i,j]
   if z:M[i,j:]=(M[i,j:]-z*M[rr,j:])%1009
  rr+=1
  if rr==N:break
 return rr

for n in range(3,11):
 R=(n-2)*(n+1);best=0
 for k in range(40):
  random.seed(n*10000+k)
  ws=[];z=0
  for l in range(R):z+=random.randint(1,20);ws.append(z)
  rank=audit(n,ws)
  best=max(best,rank)
  if best==2*n:break
 print(f'RANDOM_TROPICAL n={n} best={best} of {2*n} out of {k+1} weight patterns',flush=True)
