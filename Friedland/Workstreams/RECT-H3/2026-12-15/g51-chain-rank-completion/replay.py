"""Exact normalized G49A tests for the actual quadratic chain construction."""
import json,hashlib
import numpy as np
P=1009
def red(x):
    # Every integer intermediate in exact float elimination is < 2^42
    # in absolute value. Division by P cannot cross a non-integral floor.
    return x-P*np.floor(x/P)
def rref(A, inverse=False):
    A=np.asarray(A,dtype=np.float64).copy()%P
    m,n=A.shape
    if inverse:A=np.concatenate([A,np.eye(m)],axis=1)
    i=0
    for j in range(n):
        nz=np.flatnonzero(A[i:,j])
        if not len(nz):continue
        k=i+int(nz[0])
        if i!=k:A[[i,k]]=A[[k,i]]
        A[i,j:]=red(A[i,j:]*pow(int(A[i,j]),-1,P))
        if inverse:
            coeff=A[:,j].copy();coeff[i]=0
            A[:,j:]=red(A[:,j:]-coeff[:,None]*A[i,j:])
        else:
            A[i+1:,j:]=red(A[i+1:,j:]-A[i+1:,j,None]*A[i,j:])
        i+=1
        if i==m:break
    if inverse:
        assert i==m and np.array_equal(A[:,:n],np.eye(m))
        return A[:,n:].astype(np.int64)
    return i
def ten(X,Z):
    return (X[:,:,:,None]*Z[:,None,None,:]).reshape(X.shape[0]*X.shape[1],-1)%P
def calc(d,K,M,seed,perturb):
    rng=np.random.default_rng(seed)
    n=d+1
    p,r=divmod(M*n,K)
    assert 0<r<K and M>=2*d and K>d+1
    ell=p+1
    nchain=K-d
    lengths=[K//nchain+(i<K%nchain) for i in range(nchain)]
    assert min(lengths)>=2
    W=np.zeros((M,d),dtype=np.int64)
    U=np.zeros((K,d),dtype=np.int64)
    V=np.zeros((K,d),dtype=np.int64)
    end=[]
    at=j=0
    for m in lengths:
        for k in range(m-1):
            W[2*j,j]=1;W[2*j+1,j]=-1
            U[at+k+1,j]=1;V[at+k,j]=-1
            j+=1
        end.append(at+m-1)
        at+=m
    if perturb:
        # Every change literally lies in the ones kernel.
        R=rng.integers(0,P,(M-1,d),dtype=np.int64)
        W=(W+np.vstack([R,-R.sum(axis=0)]))%P
    ti=rng.choice(np.arange(1,450,dtype=np.int64),M,replace=False)
    B=np.hstack([W,ti[:,None]*W])%P
    Y=np.zeros((K,M),dtype=np.int64)
    for i in range(2*d,M):
        Y[end[(i-2*d)%nchain],i]=1
    Y[:,:2*d]=(np.hstack([U,V])-Y[:,2*d:]@B[2*d:])@rref(B[:2*d],inverse=True)%P
    assert np.array_equal(Y@W%P,U%P)
    assert np.array_equal(Y@(ti[:,None]*W)%P,V%P)
    assert np.all(W.sum(axis=0)%P==0)
    z=rng.integers(0,P,(M,ell),dtype=np.int64)
    coeffs=np.concatenate([Y.T[:,None,:],(ti[:,None,None]*U.T[None,:,:]+V.T[None,:,:])%P],axis=1)
    rows=ten(coeffs,z)
    priv=ten(coeffs,z[:,:p])
    extra=np.zeros((d,K,ell),dtype=np.int64);extra[:,:,-1]=U.T
    return dict(d=d,K=K,M=M,seed=seed,perturbed=perturb,private=rref(priv),full=rref(rows),
      augmented=rref(np.vstack([rows,extra.reshape(d,-1)])),
      expected=[K*p,M*n,min(K*ell,M*n+d)],
      sha256=hashlib.sha256(rows.astype('<u2').tobytes()).hexdigest())
if __name__=='__main__':
    for d,K,M in [(9,12,20),(10,13,22),(13,16,28),(19,22,40),(18,21,36),(24,27,48),(22,25,46)]:
        for i in range(12):
            v=calc(d,K,M,20261215+i,True)
            if [v['private'],v['full'],v['augmented']]==v['expected']:break
        else:raise AssertionError(v)
        print(json.dumps(v),flush=True)
