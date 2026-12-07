import numpy as np
from itertools import combinations
P=101

def rank(A,p=P):
 A=np.asarray(A,dtype=np.int64).copy()%p; m,n=A.shape;r=0
 for j in range(n):
  if r==m:break
  i=np.flatnonzero(A[r:,j])
  if not len(i):continue
  i=int(i[0])+r;A[[i,r]]=A[[r,i]]
  A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,p)%p
  A[r+1:,j:]=(A[r+1:,j:]-A[r+1:,j:j+1]*A[r,j:])%p
  r+=1
 return r

def control(t,X,Y,Z,p=P):
 t=np.asarray(t,dtype=np.int64)%p; gamma=np.array([pow(int(i),-3,p) for i in t]);s=t*t%p; a=len(t)
 A=[]
 for x,y,z in zip(X,Y,Z):
  A.extend([np.r_[x*z[0],x*z[1],np.zeros(a,dtype=int)],np.r_[t*x*z[0],t*x*z[1],np.zeros(a,dtype=int)],np.r_[gamma*x*y[0],np.zeros(a,dtype=int),x*y[1]],np.r_[s*gamma*x*y[0],np.zeros(a,dtype=int),s*x*y[1]]])
 return np.array(A)%p

if __name__=='__main__':
 t=np.arange(1,6,dtype=np.int64)
 for seed in range(1,101):
  rng=np.random.default_rng(seed);X=rng.integers(P,size=(4,5));Y=rng.integers(P,size=(4,2));Z=rng.integers(P,size=(4,2));A=control(t,X,Y,Z)
  r=rank(A)
  print('seed',seed,'rank',r)
  if r==15:
   print('t=',t.tolist()); print('X=',X.tolist());print('Y=',Y.tolist());print('Z=',Z.tolist());break
 else:raise RuntimeError
 assert all(rank(np.array([[1,t[i],pow(int(t[i]),-3,P),pow(int(t[i]),-1,P)] for i in inds]))==len(inds) for k in range(1,5) for inds in combinations(range(5),k))
 print('ALL_FIVE_CONTROL_VERIFIED')
