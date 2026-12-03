from friedland_core_tropical import tropical
import numpy as np
from scipy.optimize import linear_sum_assignment

def full(n):
 w,s,perm=tropical(n)
 N=2*n
 v=np.zeros(N,dtype=np.int64)
 for attempt in range(N+3):
  updated=False
  for i,p in enumerate(perm):
   for j in range(N):
    if w[i,j]<-1e11:continue
    new=int(v[p]+w[i,j]-w[i,p])
    if new>v[j]:v[j]=new;updated=True
  if not updated:break
 else:
  raise ValueError('potential not converge')
 u=np.array([w[i,perm[i]]-v[perm[i]] for i in range(N)])
 assert (w<=u[:,None]+v[None,:]).all()
 tight=(w==u[:,None]+v[None,:])
 assert np.all(tight[np.arange(N),perm])
 M=np.where(tight,s,0).astype('int64')
 piv=0;A=M.copy()%1009
 for j in range(N):
  q=next((k for k in range(piv,N) if A[k,j]),None)
  if q is None:continue
  A[[piv,q],:]=A[[q,piv],:]
  inv=pow(int(A[piv,j]),-1,1009)
  A[piv,j:]=A[piv,j:]*inv%1009
  for k in range(piv+1,N):
   mul=A[k,j]
   if mul:A[k,j:]=(A[k,j:]-mul*A[piv,j:])%1009
  piv+=1
 print('TROPICAL_LEADING',n,'rank',piv,'size',N,'tight edges',tight.sum(),flush=True)
 if n<=5:
  print('TIGHT MATRIX n=',n,'\n',M)
 return piv,tight,M
for n in range(3,21):full(n)
