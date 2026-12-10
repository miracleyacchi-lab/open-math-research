# Compact refactor of executed exact actual-jet checks (not separately rerun after packaging).
import numpy as np
from numba import njit
from bridge_improved import lower
@njit
def echelon(M,p,reduce_all):
    M=M.copy()%p;nr,nc=M.shape;k=0;piv=np.empty(min(nr,nc),dtype=np.int64)
    for j in range(nc):
        i=k
        while i<nr and M[i,j]==0:i+=1
        if i==nr:continue
        if i!=k:
            for l in range(nc):M[k,l],M[i,l]=M[i,l],M[k,l]
        x=1;y=0;a=M[k,j];b=p
        while b:
            q=a//b;a,b=b,a-q*b;x,y=y,x-q*y
        inv=x%p
        for l in range(j,nc):M[k,l]=(M[k,l]*inv)%p
        for i in range(0 if reduce_all else k+1,nr):
            if i==k:continue
            v=M[i,j]
            if v:
                for l in range(j,nc):M[i,l]=(M[i,l]-v*M[k,l])%p
        piv[k]=j;k+=1
        if k==nr:break
    return M,piv[:k],k
def rank(M,p):return echelon(M,p,False)[2]
def nullspace(M,p):
    M,piv,k=echelon(M,p,True);nc=M.shape[1]
    ids=set(int(x) for x in piv);B=np.zeros((nc,nc-k),dtype=np.int64);l=0
    for j in range(nc):
        if j not in ids:
            B[j,l]=1
            for i in range(k):B[piv[i],l]=(-M[i,j])%p
            l+=1
    return B
def run(b,c,H):
    r=(3*b*c+b+c)//(b+c+1);p=r-b;q=r-c;u=2*b-r;v=2*c-r
    rng=np.random.default_rng(2026121108+1009*b+101*c)
    P0=rng.integers(1,1000,(p,r),dtype=np.int64);Q0=rng.integers(1,1000,(q,r),dtype=np.int64)
    t=np.arange(1,r+1,dtype=np.int64)
    assert (H+2)*u<=r and u*v-lower(u,p,v,q,H)<=r
    for prime in (1009,1013):
        P=P0%prime;Q=Q0%prime
        A=nullspace(np.vstack((P,P*t)),prime);B=nullspace(np.vstack((Q,Q*t)),prime)
        assert A.shape==(r,u) and B.shape==(r,v)
        cross=np.zeros((p*q,u*v),dtype=np.int64)
        for j in range(H):
            d=np.array([pow(int(x+r+j+1),-1,prime) for x in t],dtype=np.int64)
            L=((P*d)@A)%prime;R=((Q*d)@B)%prime
            cross=(cross+np.kron(L,R))%prime
        diag=(A[:,:,None]*B[:,None,:]).reshape(r,u*v)%prime
        got=rank(np.vstack((cross,diag)),prime)
        print((b,c,r,H),prime,'bridge lower',lower(u,p,v,q,H),'jet',got,'/',u*v,flush=True)
        assert got==u*v
if __name__=='__main__':
    for b,c in [(49,63),(58,76),(59,76),(61,78),(67,87)]:run(b,c,3)
