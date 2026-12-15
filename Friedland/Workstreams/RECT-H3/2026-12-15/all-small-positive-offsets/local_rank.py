"""Direct multi-leaf normalized product matrices G16(i), not full tangent."""
import numpy as np
def rank(A,P):
    A=np.array(A,dtype=np.int64,copy=True)%P;r=0
    for j in range(A.shape[1]):
        p=np.flatnonzero(A[r:,j])
        if not len(p):continue
        i=r+int(p[0]);A[[r,i]]=A[[i,r]]
        A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,P)%P
        A[r+1:,j:]=(A[r+1:,j:]-A[r+1:,j,None]*A[r,None,j:])%P
        r+=1
        if r==A.shape[0]:break
    return r
rng=np.random.default_rng(2026121505)
count=0
for t in (4,7,12,16):
 for A,B in ((t+1,t+1),(t+1,t+4)):
  for w in (1,2,3,t-1):
   for trans in (0,1):
    P=1009;N=A*B-w
    for k in range(5):
     x=rng.integers(0,P,(N-1,A),dtype=np.int64);y=rng.integers(0,P,(N-1,B),dtype=np.int64)
     v=rng.integers(0,P,B if trans else A,dtype=np.int64)
     rows=[np.outer(xx,yy).ravel() for xx,yy in zip(x,y)]
     if trans:rows+=[np.outer(x[0],v).ravel()]+[np.outer(x[0],y[i]).ravel() for i in range(1,w+1)]
     else:rows+=[np.outer(v,y[0]).ravel()]+[np.outer(x[i],y[0]).ravel() for i in range(1,w+1)]
     assert len(rows)==A*B
     if rank(rows,P)==A*B:count+=1;break
     print('rejected sample',t,A,B,w,trans,k,flush=True)
    else:raise AssertionError((t,A,B,w,trans))
print('G16 normalized multi-leaf exact product ranks',count,flush=True)
