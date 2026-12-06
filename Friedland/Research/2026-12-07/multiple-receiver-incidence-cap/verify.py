import numpy as np
from math import gcd
from scan import params, old, test, cd

# All elimination is exact in GF(p); these test sizes keep int64 products/sums far below overflow.
def rref(A,p):
    A=np.array(A,dtype=np.int64,copy=True)%p
    m,n=A.shape; piv=[]; k=0
    for j in range(n):
        if k==m:break
        nz=np.flatnonzero(A[k:,j])
        if not len(nz):continue
        i=k+nz[0]; A[[k,i]]=A[[i,k]]
        A[k,j:]=A[k,j:]*pow(int(A[k,j]),-1,p)%p
        col=A[:,j].copy();col[k]=0
        A[:,j:]=(A[:,j:]-col[:,None]*A[k,j:])%p
        piv.append(j);k+=1
    return A,piv

def null(A,p):
    R,J=rref(A,p);n=R.shape[1];K=[i for i in range(n) if i not in J]
    X=np.zeros((n,len(K)),dtype=np.int64);X[K,np.arange(len(K))]=1
    X[J,:]=-R[:len(J),K]%p
    assert not np.any(A@X%p)
    return X

def rank(A,p):return len(rref(A,p)[1])

def verify_layout(K,m,k,D,d,L,e,q,h,p,rng):
    f=m-k*L
    if f<=0:
        sizes=[m//k+(i<m%k) for i in range(k)]
        assert min(sizes)>=1 and max(sizes)<=L
        G=np.zeros((k,m),dtype=np.int64);pos=0
        for i,s in enumerate(sizes):G[i,pos:pos+s]=1;pos+=s
        w=0;jet=0
    else:
        sources=[list(range(i*(L+1),(i+1)*(L+1))) for i in range(f)]
        start=f*(L+1)
        recv=[list(range(start+i*L,start+(i+1)*L)) for i in range(k-f)]
        assert start+(k-f)*L==m
        w=k-f*(q+1); assert w*e>=f*h and w>=0
        G=np.zeros((k,m),dtype=np.int64)
        for i,inds in enumerate(sources):G[i,inds]=1
        for i,inds in enumerate(recv):G[f+i,inds]=1
        lambdas=[null(np.concatenate([K[i] for i in inds],axis=1).T,p).T for inds in recv]
        assert all(lam.shape==(e,D) for lam in lambdas)
        residues=[]
        for s,inds in enumerate(sources):
            U=null(np.concatenate([K[i] for i in inds],axis=1),p)
            assert U.shape[1]==d-e
            assert all(rank(np.concatenate([K[i] for i in inds if i!=omit],axis=1),p)==L*d for omit in inds)
            A=[K[i]@U[j*d:(j+1)*d]%p for j,i in enumerate(inds)]
            assert all(rank(x,p)==d-e for x in A)
            E=[]
            for j in range(q):
                rec=s*q+j
                G[f+rec,inds[0]]=1
                E.append(lambdas[rec]@A[0]%p)
            T=null(np.concatenate(E,axis=0),p) if E else np.eye(d-e,dtype=np.int64)
            assert T.shape[1]==h
            residues.append([x@T%p for x in A])
        J=np.zeros((w*e,f*h),dtype=np.int64)
        for j in range(w):
            rec=f*q+j;lam=lambdas[rec]
            for s,inds in enumerate(sources):
                coef=rng.integers(p,size=L+1,dtype=np.int64)
                G[f+rec,inds]=coef
                J[j*e:(j+1)*e,s*h:(s+1)*h]=sum(int(c)*(lam@A%p) for c,A in zip(coef,residues[s]))%p
        jet=rank(J,p);assert jet==f*h
    assert rank(G,p)==k
    M=np.concatenate([(G[:,i,None,None]*K[i][None,:,:]).reshape(k*D,d)%p for i in range(m)],axis=1)
    rr=rank(M,p);assert rr==m*d
    return (m,k,max(0,f),w,jet,rr)

# All cases below fail the preceding pairwise sufficient condition.
CASES=[(4,11,5,18),(5,10,5,23),(5,16,8,37),(5,19,6,52),(5,22,7,60),
       (6,15,8,44),(7,17,6,71),(10,14,6,88),(6,21,7,None)]
def main():
    counts={'all_r':0,'strict_prefix':0,'perfect':0}
    for p in [1009,1013]:
        for idx,(a,b,d,c) in enumerate(CASES):
            z=params(a,b,d);assert z is not None
            S,D,r,L,e,u,q,h,B=z
            if c is None:c=r*S//D
            k=r-c;v=cd(h,B-e+1)
            assert cd(a*b*c,S+c)==r and not old(z,b) and test(z,b,r,k)
            assert L<e+h-1 and v>=2
            rng=np.random.default_rng(82317+100*idx+p)
            X=rng.integers(p,size=(r,a),dtype=np.int64);Y=rng.integers(p,size=(r,b),dtype=np.int64)
            H=null((X[:,:,None]*Y[:,None,:]).reshape(r,a*b),p);assert H.shape[1]==D
            H3=H.reshape(a,b,D);K=[]
            for i in range(r):
                A=np.concatenate([(H3*Y[i][None,:,None]).sum(axis=1),(H3*X[i][:,None,None]).sum(axis=0)],axis=0)%p
                N=null(A,p);assert N.shape[1]==d;K.append(N)
            full=verify_layout(K,r,k,D,d,L,e,q,h,p,rng);counts['all_r']+=1
            counts['perfect']+=int(r*S==c*D)
            ms=[m for m in range(1,r) if m-cd(m*d,D)*L>0 and cd(m*d,D)*D>m*d and test(z,b,m)]
            pref=verify_layout(K,max(ms),cd(max(ms)*d,D),D,d,L,e,q,h,p,rng) if ms else None
            counts['strict_prefix']+=int(pref is not None)
            print(f'GF({p}) (a,b,c;r)={(a,b,c,r)} (d,L,e,u,q,h,B,v)={(d,L,e,u,q,h,B,v)} all_r={full} strict_prefix={pref}',flush=True)
    print('ALL_ACTUAL_LAYOUTS_VERIFIED',counts,flush=True)
if __name__=='__main__':main()
