"""Exact GF(1009) reduced tall-extension rank, and integer allocation audit."""
import numpy as np
from collections import Counter
P=1009
def kernel(A):
    A=np.array(A,dtype=np.int64,copy=True)%P
    rows,cols=A.shape
    piv=[]
    for j in range(cols):
        k=len(piv)
        idx=np.flatnonzero(A[k:,j])
        if not len(idx):continue
        i=k+int(idx[0]); A[[i,k]]=A[[k,i]]
        A[k]=A[k]*pow(int(A[k,j]),-1,P)%P
        t=A[:,j].copy(); t[k]=0
        A=(A-t[:,None]*A[k])%P
        piv.append(j)
        if len(piv)==rows: break
    free=[j for j in range(cols) if j not in piv]
    V=np.zeros((cols,len(free)),dtype=np.int64)
    V[free]=np.eye(len(free),dtype=np.int64)
    V[piv]=-A[:len(piv),free]%P
    return V


def verify(a,b,c,seed):
    L=a+b-2; E=2*L+1; r=a*b-E
    assert r==(a*b*c+L+c-1)//(L+c)
    assert 4<=a<=b<c<(a-1)*(b-1)
    K=r-2*c; P0=c-K; sigma=K*L-c
    assert K>=3 and P0>=K and (a-5)*(b-5)>=4*((P0+K-1)//K)
    q,s=divmod(P0,K)
    group=list(range(K))*q+list(range(1,s+1))
    assert len(group)==P0 and all(group[j]!=group[j-1] for j in range(P0))
    rng=np.random.default_rng(seed)
    x=rng.integers(0,P,(r,a)); y=rng.integers(0,P,(r,b))
    radial=np.einsum("ri,rj->rij",x,y).reshape(r,a*b)%P
    W=kernel(radial)
    assert W.shape==(a*b,E)
    F=W.reshape(a,b,E)
    xjet=np.einsum("ri,ije->rje",x,F)%P
    yjet=np.einsum("rj,ije->rie",y,F)%P
    jet=np.concatenate((xjet,yjet),axis=1)
    for g in range(K):
        a0=2*P0+3*g
        assert kernel(jet[a0:a0+3].reshape(-1,E)).shape[1]==0
    coeff=np.zeros((P0,E),dtype=np.int64)
    for j in range(P0):
        i=(j-1)%P0
        cut=np.vstack([jet[2*j:2*j+2].reshape(-1,E),(y[i*2+1]@xjet[i*2])%P,(y[i*2]@xjet[i*2+1])%P])
        S=kernel(cut)
        assert S.shape==(E,1)
        coeff[j]=S[:,0]
    cl=[]
    for g in range(K):
        J=[j for j in range(P0) if group[j]==g]
        t=len(J); a0=2*P0+3*g
        M=np.zeros((3,a+b,E+t),dtype=np.int64)
        M[:,:,:E]=jet[a0:a0+3]
        for i,j in enumerate(J):
            p=i%2
            M[p,:,E+i]=-(jet[a0+p]@coeff[j])%P
        C=M.reshape(-1,E+t)
        assert kernel(C).shape[1]==0, (a,b,c,g)
        cl.append(t)
    return (r,E,K,min(cl),max(cl),sigma)
for a,b,c in [(16,16,97),(13,37,190),(15,27,160),(16,42,277),(18,33,245),(19,19,142)]:
    L=a+b-2;r=a*b-(2*L+1)
    if r!=(a*b*c+L+c-1)//(L+c):
        c=r*L//(2*L+1)
    for seed in range(20261215,20261240):
        try:
            dims=verify(a,b,c,seed)
            break
        except AssertionError:continue
    else:raise AssertionError((a,b,c))
    print("actual reverse-incidence global derivative",a,b,c,seed,dims)
