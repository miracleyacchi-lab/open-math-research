import numpy as np
from numba import njit
from verify import full_columns

@njit
def rankmod(A,p):
    m,n=A.shape;r=0
    # inverse table exact field arithmetic
    inv=np.zeros(p,np.int64);inv[1]=1
    for i in range(2,p):inv[i]=p-(p//i)*inv[p%i]%p
    for j in range(n):
        k=r
        while k<m and A[k,j]==0:k+=1
        if k==m:continue
        if k!=r:
            for l in range(j,n): A[k,l],A[r,l]=A[r,l],A[k,l]
        d=inv[A[r,j]]
        for l in range(j,n):A[r,l]=A[r,l]*d%p
        for k in range(r+1,m):
            c=A[k,j]
            if c:
                for l in range(j,n): A[k,l]=(A[k,l]-c*A[r,l])%p
        r+=1
        if r==m:return r
    return r

def run():
  for p in (1009,1013):
    for u,s in [(5,2),(5,7),(7,3),(9,4)]:
        rng=np.random.default_rng(13579+p+100*u+s)
        v=u+2*s;n=2*s+2;r=u*(s+1);A=[]
        for j in range(r):
            x=rng.integers(1,p,u);y=rng.integers(1,p,v);z=np.zeros(n,dtype=np.int64)
            k=j//u;z[2*k:2*k+2]=rng.integers(1,p,2)
            A.extend(full_columns(x,y,z))
        rank=rankmod(np.asarray(A,dtype=np.int64)%p,p)
        assert rank==u*v*n,(u,v,n,r,p,rank)
        print('literal full tensor Jacobian',p,(u,v,n),r,rank,flush=True)
if __name__=='__main__':run()
