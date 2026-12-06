import numpy as np
from math import gcd,lcm
from scan import params,layout,old_cap,new_cap,feasible_one,feasible,cd

def rref(A,p,full=True):
    A=np.array(A,dtype=np.int64,copy=True)%p
    m,n=A.shape; piv=[]; k=0
    for j in range(n):
        if k==m:break
        nz=np.flatnonzero(A[k:,j])
        if not len(nz):continue
        i=k+nz[0]; A[[k,i]]=A[[i,k]]
        A[k,j:]=A[k,j:]*pow(int(A[k,j]),-1,p)%p
        start=0 if full else k+1
        col=A[start:,j].copy()
        if full:col[k]=0
        A[start:,j:]=(A[start:,j:]-col[:,None]*A[k,j:])%p
        piv.append(j);k+=1
    return A,piv

def null(A,p):
    R,J=rref(A,p);n=R.shape[1];K=[i for i in range(n) if i not in J]
    X=np.zeros((n,len(K)),dtype=np.int64);X[K,np.arange(len(K))]=1
    X[J,:]=-R[:len(J),K]%p
    assert not np.any(A@X%p)
    return X

def rank(A,p):return len(rref(A,p,False)[1])

# All are newly certified by the two-sided test, relative to the preceding
# multi-receiver cap+divisibility in the same orientation, or the q=0 extension.
CASES=[(4,12,21,5),(5,11,26,5),(5,13,31,6),(5,15,36,7),
       (5,19,45,9),(5,21,49,10),(5,12,22,9),(6,15,38,11),
       (10,10,54,7),(15,16,144,11)]

def test(a,b,c,d,p,seed):
    z=params(a,b,d);S,D,r,L,e,u,q,h,B1,B=z
    k=r-c;lay=layout(z,b,r,k,True);f,w,v,slack=lay
    Gdiv=lcm(gcd(r,a),gcd(r,b),gcd(r,c));cap=new_cap(z,lay)
    assert f>0 and h>0 and B1<e and cap<Gdiv and cd(a*b*c,S+c)==r
    prev=layout(z,b,r,k);prev=None if prev is None else old_cap(z,prev)
    assert prev is None or prev>=Gdiv
    rng=np.random.default_rng(seed)
    X=rng.integers(p,size=(r,a),dtype=np.int64);Y=rng.integers(p,size=(r,b),dtype=np.int64)
    H=null((X[:,:,None]*Y[:,None,:]).reshape(r,a*b),p);assert H.shape[1]==D
    H3=H.reshape(a,b,D);K=[]
    for i in range(r):
        A=np.concatenate([(H3*Y[i][None,:,None]).sum(axis=1),(H3*X[i][:,None,None]).sum(axis=0)%p],axis=0)%p
        N=null(A,p);assert N.shape[1]==d;K.append(N)
    sources=[list(range(i*(L+1),(i+1)*(L+1))) for i in range(f)]
    start=f*(L+1);recv=[list(range(start+i*L,start+(i+1)*L)) for i in range(k-f)]
    assert start+(k-f)*L==r
    G=np.zeros((k,r),dtype=np.int64)
    for i,inds in enumerate(sources):G[i,inds]=1
    for i,inds in enumerate(recv):G[f+i,inds]=1
    lambdas=[null(np.concatenate([K[i] for i in inds],axis=1).T,p).T for inds in recv]
    assert all(lam.shape==(e,D) for lam in lambdas)
    residues=[]
    for s,inds in enumerate(sources):
        U=null(np.concatenate([K[i] for i in inds],axis=1),p);assert U.shape[1]==d-e
        assert all(rank(np.concatenate([K[i] for i in inds if i!=omit],axis=1),p)==L*d for omit in inds)
        A=[K[i]@U[j*d:(j+1)*d]%p for j,i in enumerate(inds)]
        E=[]
        for j in range(q):
            rec=s*q+j;G[f+rec,inds[0]]=1;E.append(lambdas[rec]@A[0]%p)
        T=null(np.concatenate(E,axis=0),p) if E else np.eye(d-e,dtype=np.int64)
        assert T.shape[1]==h
        residues.append([x@T%p for x in A])
    J=np.zeros((w*e,f*h),dtype=np.int64)
    for j in range(w):
        rec=f*q+j;lam=lambdas[rec]
        for s,inds in enumerate(sources):
            coef=rng.integers(p,size=L+1,dtype=np.int64)
            G[f+rec,inds]=coef
            J[j*e:(j+1)*e,s*h:(s+1)*h]=sum(int(x)*(lam@A%p) for x,A in zip(coef,residues[s]))%p
    jr=rank(J,p);assert jr==f*h and rank(G,p)==k
    # For small cases, independently verify literal all-r Gale matrix too.
    # For the large case, exact triangular elimination above is the certificate.
    literal=None
    if r*d<=800:
        M=np.concatenate([(G[:,i,None,None]*K[i][None,:,:]).reshape(k*D,d)%p for i in range(r)],axis=1)
        literal=rank(M,p);assert literal==r*d
    return r,prev,cap,Gdiv,(f,h,w,e,v,slack),jr,literal,feasible_one(z,lay,Gdiv)

if __name__=='__main__':
    n=lit=0
    for p in (1009,1013):
        for i,(a,b,c,d) in enumerate(CASES):
            for attempt in range(5):
                try:
                    r,prev,cap,g,info,jr,rr,one=test(a,b,c,d,p,9017+100*i+attempt);break
                except AssertionError:
                    if attempt==4:raise
            n+=1;lit+=rr is not None
            print(f'GF({p}) {(a,b,c,r)} prior={prev} new_cap={cap} G={g} layout(f,h,w,e,v,slack)={info} shared_rank={jr} literal_rank={rr} one_dim_test_allows_G={one} attempt={attempt+1}',flush=True)
    print(f'ALL_TRIANGULAR_CERTIFICATES_VERIFIED {n} LITERAL_FULL_GALE {lit}',flush=True)
