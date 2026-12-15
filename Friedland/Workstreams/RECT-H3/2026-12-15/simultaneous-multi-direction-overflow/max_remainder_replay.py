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




def verify(a,b,c,Y,seed):
    L=a+b-2; E=2*L+Y; r=a*b-E; q=Y-1
    assert r==(a*b*c+L+c-1)//(L+c)
    assert 4<=a<=b<c<(a-1)*(b-1) and L%Y==q
    K=r-2*c; P0=c-K; sigma=K*L-Y*c
    h=(L-Y-q)//Y; spillcount=P0-K*h
    assert spillcount>0 and Y*spillcount<=K*q
    ordinary=K*h
    rng=np.random.default_rng(seed)
    x=rng.integers(0,P,(r,a)); y=rng.integers(0,P,(r,b))
    radial=np.einsum("ri,rj->rij",x,y).reshape(r,a*b)%P
    W=kernel(radial)
    assert W.shape==(a*b,E)
    F=W.reshape(a,b,E)
    xjet=np.einsum("ri,ije->rje",x,F)%P
    yjet=np.einsum("rj,ije->rie",y,F)%P
    jet=np.concatenate((xjet,yjet),axis=1)
    coeff=np.zeros((P0,E,Y),dtype=np.int64)
    for j in range(P0):
        i=(j-1)%P0
        cut=np.vstack([jet[2*j:2*j+2].reshape(-1,E),(y[i*2+1]@xjet[i*2])%P,(y[i*2]@xjet[i*2+1])%P])
        S=kernel(cut)
        assert S.shape==(E,Y)
        coeff[j]=S
    roles=[]
    for j in range(ordinary,P0,q):
        group=list(range(j,min(P0,j+q)))
        roles += [group]+[[j0] for j0 in group]
    roles += [[] for _ in range(K-len(roles))]
    endpoint_tests=middle_tests=0
    for g,spills in enumerate(roles):
        a0=2*P0+3*g
        assert kernel(jet[a0:a0+3].reshape(-1,E)).shape[1]==0
        M=np.zeros((3,a+b,E+Y*h),dtype=np.int64)
        M[:,:,:E]=jet[a0:a0+3]
        for i,j in enumerate(range(g,ordinary,K)):
            C=slice(E+Y*i,E+Y*i+Y)
            M[0,:,C]=-(jet[a0]@coeff[j])%P
            M[1,:,C]=-(i+2)*(jet[a0+1]@coeff[j])%P
        C=M.reshape(-1,E+Y*h)
        assert kernel(C).shape[1]==0
        if not spills:continue
        H=kernel(C.T).T
        def eval_arm(spill,pivot):
            X=np.zeros((3,a+b,Y),dtype=np.int64)
            X[pivot]=jet[a0+pivot]@coeff[spill]%P
            return H@X.reshape(-1,Y)%P
        if len(spills)==1:
            images=[eval_arm(spills[0],i) for i in [0,1]]
            Z=np.concatenate(images,axis=1)
            assert kernel(Z).shape[1]==2*Y-q
            basis=[]
            for i in range(Z.shape[0]):
                if kernel(Z[basis+[i]]).shape[1] < 2*Y-len(basis):
                    basis.append(i)
                if len(basis)==q:break
            B,C0=[M0[basis] for M0 in images]
            vec=[]
            for t in range(Y):
                v=kernel((B+t*C0)%P)
                assert v.shape==(Y,1)
                vec.append(v)
            assert kernel(np.hstack(vec)).shape[1]==0
            endpoint_tests+=1
        else:
            for j in spills:
                A=eval_arm(j,0)
                assert kernel(A).shape[1]==1
                middle_tests+=1
    return (r,E,K,spillcount,sigma,endpoint_tests,middle_tests)
for Y in [4,5]:
    a,b,c=2*Y+1,5*Y*Y-2*Y,(Y-1)*(5*Y*Y-1)
    for seed in range(20261215,20261245):
        try:
            result=verify(a,b,c,Y,seed)
            break
        except (AssertionError,StopIteration):continue
    else:raise AssertionError((a,b,c,Y))
    print("anchored-budget exact actual derivative",a,b,c,Y,seed,result)
