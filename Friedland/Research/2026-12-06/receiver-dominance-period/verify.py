import numpy as np
from scan import criterion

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

def attempt(a,b,d,p,seed):
    S,D,r,L,q=criterion(a,b,d)
    assert r>=D
    rng=np.random.default_rng(seed)
    X=rng.integers(p,size=(r,a),dtype=np.int64);Y=rng.integers(p,size=(r,b),dtype=np.int64)
    H=null((X[:,:,None]*Y[:,None,:]).reshape(r,a*b),p)
    if H.shape[1]!=D:return None
    H3=H.reshape(a,b,D);K=[]
    # All literal selected normals in the one-period block. All r radials enter H.
    for i in range(D):
        x,y=X[i],Y[i]
        A=np.concatenate([(H3*y[None,:,None]).sum(axis=1),(H3*x[:,None,None]).sum(axis=0)],axis=0)%p
        k=null(A,p)
        if k.shape[1]!=d:return None
        K.append(k)
    src=K[:L+1];M=np.concatenate(src,axis=1);U=null(M,p)
    t=d-1
    if U.shape[1]!=t:return None
    if any(rank(np.concatenate([k for j,k in enumerate(src) if j!=i],axis=1),p)!=L*d for i in range(L+1)):return None
    # Components of a source relation, viewed in H.
    comps=[k@U[i*d:(i+1)*d]%p for i,k in enumerate(src)]
    R=[];lam=[]
    for i in range(t):
        group=K[L+1+i*L:L+1+(i+1)*L]
        w=null(np.concatenate(group,axis=1).T,p).T
        if w.shape!=(1,D):return None
        lam.append(w)
        R.append(np.concatenate([w@C%p for C in comps],axis=0))
    if rank(np.concatenate(R[:q],axis=0),p)!=t:return None
    coeff=rng.integers(p,size=(t,L+1),dtype=np.int64)
    J=np.array([coeff[i]@R[i]%p for i in range(t)])
    if rank(J,p)!=t:return None
    # Independent literal verification of the perturbed block-period Gale matrix.
    G=np.zeros((d,D),dtype=np.int64);G[0,:L+1]=1
    G[1:,:L+1]=coeff
    for i in range(t):G[i+1,L+1+i*L:L+1+(i+1)*L]=1
    assert rank(G,p)==d
    # Triangular variation: source row unchanged, each receiver gets source terms.
    A=np.concatenate([(G[:,i,None,None]*k[None,:,:]).reshape(d*D,d)%p for i,k in enumerate(K)],axis=1)
    rr=rank(A,p)
    if rr!=d*D:return None
    return L,q,t,rr

CASES=[(4,27,7),(5,24,13),(5,40,7),(6,11,7),(6,30,11),(7,12,4),(7,20,3),(7,28,16),(8,17,11),(10,13,5)]
if __name__=='__main__':
    for p in [1009,1013]:
        for i,(a,b,d) in enumerate(CASES):
            for j in range(8):
                v=attempt(a,b,d,p,6182+100*i+j)
                if v is not None:break
            assert v is not None,(a,b,d,p)
            L,q,t,rr=v
            print(f'GF({p}) a={a} b={b} d={d} L={L} q={q}: joint_rank={t}, jet_rank={t}, literal_period_rank={rr}, attempt={j+1}',flush=True)
    print('ALL_ACTUAL_PERIODS_VERIFIED')
