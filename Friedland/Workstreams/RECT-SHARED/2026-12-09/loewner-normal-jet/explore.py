import numpy as np
from itertools import product
from numba import njit
@njit
def rank(M,p=1009):
    A=M.copy()%p; m,n=A.shape;k=0
    for j in range(n):
        i=k
        while i<m and A[i,j]==0:i+=1
        if i==m:continue
        for x in range(j,n):A[k,x],A[i,x]=A[i,x],A[k,x]
        v=A[k,j]; inv=1;ex=p-2
        while ex:
            if ex%2:inv=inv*v%p
            v=v*v%p;ex//=2
        for x in range(j,n):A[k,x]=A[k,x]*inv%p
        for i in range(k+1,m):
            t=A[i,j]
            if t:
                for x in range(j,n):A[i,x]=(A[i,x]-t*A[k,x])%p
        k+=1
        if k==m:break
    return k

def holes(r,p,offset=0):return np.array([(i*r//p+offset)%r for i in range(p)],dtype=np.int64)
def U1(r,P):return np.array([i for i in range(r) if i not in P and (i+1)%r not in P],dtype=np.int64)

def mat(r,P,Q,w):
    U=U1(r,P);V=U1(r,Q);uu,vv=np.meshgrid(U,V,indexing='ij');ii,jj=np.meshgrid(P,Q,indexing='ij');u,v=uu.ravel(),vv.ravel();i,j=ii.ravel(),jj.ravel();s=(u+v)%r
    d=(i[:,None]-u)%r+(j[:,None]-v)%r
    M=np.vstack([(np.arange(r)[:,None]==s).astype(np.int64), np.where(d<r-1,w[(d+1)%r],0)])
    return M

def trial(b,c,seed=1):
    r=(3*b*c+b+c)//(b+c+1);p=r-b;q=r-c;u=b-p;v=c-q
    P=holes(r,p);Q=holes(r,q);rng=np.random.default_rng(seed+b*100+c);w=rng.integers(0,1009,r,dtype=np.int64)
    M=mat(r,P,Q,w);rk=rank(M);print(b,c,r,p,q,u*v,rk, u*v-rk,flush=True)
if __name__=='__main__':
    for b,c in [(5,6),(5,7),(6,7),(6,8),(6,9),(7,8),(7,9),(7,10),(8,9),(8,11),(10,14),(14,18),(14,20),(15,20),(15,24),(20,24),(21,24),(23,33),(25,39),(30,40),(40,60)]:trial(b,c)
