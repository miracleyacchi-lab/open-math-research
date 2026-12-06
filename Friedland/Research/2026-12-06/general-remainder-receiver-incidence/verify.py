import numpy as np
from scan import criterion, cd

def rref(A,p):
    A=np.array(A,dtype=np.int64,copy=True)%p
    m,n=A.shape; piv=[]; k=0
    for j in range(n):
        nz=np.flatnonzero(A[k:,j])
        if not len(nz):continue
        i=k+nz[0]; A[[k,i]]=A[[i,k]]
        A[k,j:]=A[k,j:]*pow(int(A[k,j]),-1,p)%p
        col=A[:,j].copy();col[k]=0
        A[:,j:]=(A[:,j:]-col[:,None]*A[k,j:])%p
        piv.append(j);k+=1
        if k==m:break
    return A,piv

def null(A,p):
    R,J=rref(A,p);n=R.shape[1];K=[i for i in range(n) if i not in J]
    X=np.zeros((n,len(K)),dtype=np.int64);X[K,np.arange(len(K))]=1
    X[J,:]=-R[:len(J),K]%p
    return X

def rank(A,p):return len(rref(A,p)[1])

def check(K,m,D,d,L,e,p,rng):
    k=cd(m*d,D);j=m-k*L
    assert j>0
    n=L+j;N=k-1;t=j*d-e
    assert t>0 and N*e>=t and n+L*N==m
    src=K[:n];U=null(np.concatenate(src,axis=1),p)
    assert U.shape[1]==t
    comps=[A@U[i*d:(i+1)*d]%p for i,A in enumerate(src)]
    G=np.zeros((k,m),dtype=np.int64);G[0,:n]=1
    J=[]
    for k0 in range(N):
        i=n+L*k0
        lam=null(np.concatenate(K[i:i+L],axis=1).T,p).T
        assert lam.shape==(e,D)
        coeff=rng.integers(p,size=n,dtype=np.int64)
        G[k0+1,:n]=coeff;G[k0+1,i:i+L]=1
        J.append(sum(int(x)*(lam@C%p) for x,C in zip(coeff,comps))%p)
    jr=rank(np.concatenate(J,axis=0),p)
    assert rank(G,p)==k
    M=np.concatenate([(G[:,i,None,None]*K[i][None,:,:]).reshape(k*D,d)%p for i in range(m)],axis=1)
    rr=rank(M,p)
    assert rr==m*d and jr==t
    return m,k,t,N*e,rr

def attempt(a,b,d,p,seed):
    S,D,r,L,e,u,g,n,N,t,q=criterion(a,b,d)
    P=D//g;assert r>=P
    rng=np.random.default_rng(seed)
    X=rng.integers(p,size=(r,a),dtype=np.int64);Y=rng.integers(p,size=(r,b),dtype=np.int64)
    H=null((X[:,:,None]*Y[:,None,:]).reshape(r,a*b),p)
    assert H.shape[1]==D
    H3=H.reshape(a,b,D);K=[]
    for i in range(P):
        x,y=X[i],Y[i]
        A=np.concatenate([(H3*y[None,:,None]).sum(axis=1),(H3*x[:,None,None]).sum(axis=0)],axis=0)%p
        B=null(A,p);assert B.shape[1]==d;K.append(B)
    full=check(K,P,D,d,L,e,p,rng)
    prefixes=[m for m in range(1,P) if m-cd(m*d,D)*L>0 and cd(m*d,D)*D>m*d]
    prefix=check(K,max(prefixes),D,d,L,e,p,rng) if prefixes else None
    return full,prefix,(L,e,g,q,N)

CASES=[(5,14,3),(5,19,5),(6,18,5),(6,27,4),(6,34,5),(7,44,5),(7,49,5),(8,65,6),(5,11,6)]
if __name__=='__main__':
    nf=npf=0
    for p in [1009,1013]:
        for i,(a,b,d) in enumerate(CASES):
            for j in range(5):
                try:
                    full,prefix,info=attempt(a,b,d,p,79421+100*i+j);break
                except AssertionError:
                    if j==4:raise
            print(f'GF({p}) (a,b,d)={a,b,d} (L,e,g,q,N)={info} full (labels,rows,kernel_dim,receiver_dim,literal_rank)={full} prefix={prefix} attempt={j+1}',flush=True)
            nf+=1;npf+=prefix is not None
    print(f'ALL_VERIFIED full={nf} strict_nonsquare_prefix={npf}',flush=True)
