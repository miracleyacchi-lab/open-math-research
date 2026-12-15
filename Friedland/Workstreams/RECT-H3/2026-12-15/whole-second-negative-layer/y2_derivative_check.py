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
    L=a+b-2; E=2*L+2; r=a*b-E
    assert r==(a*b*c+L+c-1)//(L+c)
    assert 4<=a<=b<c<(a-1)*(b-1)
    K=r-2*c; P0=c-K; sigma=K*L-2*c
    assert K>=1 and P0>=2
    cap=(L-2)//2
    q,s=divmod(P0,K)
    overflow=max(0,P0-K*cap)
    if overflow:
        assert L%2 and 2*overflow<=K
        ordinary=K*cap
        groups=[list(range(g,ordinary,K)) for g in range(K)]
        shared=[ordinary+g//2 if g<2*overflow else None for g in range(K)]
    else:
        order=list(range(K))*q+list(range(1,s+1))
        groups=[[j for j in range(P0) if order[j]==g] for g in range(K)]
        shared=[None]*K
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
    coeff=np.zeros((P0,E,2),dtype=np.int64)
    for j in range(P0):
        i=(j-1)%P0
        cut=np.vstack([jet[2*j:2*j+2].reshape(-1,E),(y[i*2+1]@xjet[i*2])%P,(y[i*2]@xjet[i*2+1])%P])
        S=kernel(cut)
        assert S.shape==(E,2)
        coeff[j]=S
    for g,J in enumerate(groups):
        t=2*len(J); a0=2*P0+3*g
        M=np.zeros((3,a+b,E+t),dtype=np.int64)
        M[:,:,:E]=jet[a0:a0+3]
        for i,j in enumerate(J):
            C=slice(E+2*i,E+2*i+2)
            if overflow:
                M[0,:,C]=-(jet[a0]@coeff[j])%P
                M[1,:,C]=-(i+2)*(jet[a0+1]@coeff[j])%P
            else:
                p=i%2
                M[p,:,C]=-(jet[a0+p]@coeff[j])%P
        C=M.reshape(-1,E+t)
        assert kernel(C).shape[1]==0, (a,b,c,g)
        if shared[g] is not None:
            H=kernel(C.T).T
            spill=coeff[shared[g]]
            images=[]
            for i in [0,1]:
                X=np.zeros((3,a+b,2),dtype=np.int64)
                X[i]=jet[a0+i]@spill%P
                images.append(H@X.reshape(-1,2)%P)
            Z=np.concatenate(images,axis=1)
            assert kernel(Z).shape[1]==3  # left quotients both take values on the same literal residual line
            k0=np.flatnonzero(np.any(Z,axis=1))[0]
            assert kernel(Z[k0].reshape(2,2)).shape[1]==0  # two actual independent covectors on one shared receiver
    return (r,E,K,overflow,sigma)
def run(a,b,c):
    for seed in range(20261215,20261240):
        try:
            out=verify(a,b,c,seed)
            break
        except AssertionError:continue
    else:raise AssertionError((a,b,c))
    print("actual derivative Y=2",a,b,c,seed,out)
# Check every format omitted by the ordinary and odd-overflow theorems.
cases=[]
for a in range(5,10):
    hi_b=max(19-a,(a-1)**2 if a<7 else 19-a)
    for b in range(a,hi_b+1):
        L=a+b-2; E=2*L+2; r=a*b-E
        lo=max(b+1,(r-1)*L//(E+1)+1)
        hi=min((a-1)*(b-1)-1,r*L//E)
        for c in range(lo,hi+1):
            K=r-2*c; P0=c-K
            overflow=2*((P0+K-1)//K)>L-2
            if not overflow and L>=17:continue
            if overflow and a>=7 and b>=9 and L>=18:continue
            cases.append((a,b,c))
for item in cases:run(*item)
print("TOTAL complementary",len(cases))
for item in [(7,34,77),(7,36,82),(8,21,54),(9,16,46),(9,60,199),(10,13,41),(11,12,42),(12,21,91),(15,16,87),(16,25,156)]:run(*item)
