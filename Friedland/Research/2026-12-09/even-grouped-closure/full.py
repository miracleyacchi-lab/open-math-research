from literal import rank
from verify import R
import numpy as np, hashlib,sys
for arg in sys.argv[1:]:
 a,m=map(int,arg.split(','));r=R(a,m);rng=np.random.default_rng(2026120921+m+(a-4)*100003);X=rng.integers(1,997,(r,a));Y=rng.integers(1,997,(r,m));Z=rng.integers(1,997,(r,m));M=[]
 for x,y,z in zip(X,Y,Z):
  for j in range(a):
   v=np.zeros((a,m,m),np.int64);v[j,:,:]=np.outer(y,z);M.append(v.ravel())
  for j in range(m):
   v=np.zeros((a,m,m),np.int64);v[:,j,:]=np.outer(x,z);M.append(v.ravel());v=np.zeros((a,m,m),np.int64);v[:,:,j]=np.outer(x,y);M.append(v.ravel())
 M=np.array(M);rk=rank(M,1009)
 print(a,m,r,M.shape,rk,hashlib.sha256(b''.join(t.astype('<i8').tobytes() for t in (X,Y,Z))).hexdigest(),flush=True)
 assert rk==a*m*m
