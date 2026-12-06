import numpy as np
from math import gcd
from scan import new, cd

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

def verify_layout(K,m,D,d,L,e,q,h,p,rng):
    k=cd(m*d,D);f=m-k*L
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
        w=cd(f*h,e); assert f*q+w<=k-f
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

CASES=[(4,8,4),(5,18,6),(5,15,5),(6,30,6),(4,21,5),(5,24,8),(4,42,10),(5,41,10),(6,65,9),(5,33,11)]
# Last case is checked by the same theorem predicate before it is used.
def main():
    counts={'full':0,'prefix':0,'all_r':0}
    for p in [1009,1013]:
        for idx,(a,b,d) in enumerate(CASES):
            z=new(a,b,d);assert z is not None,(a,b,d)
            S,D,r,L,e,u,q,h,B=z;P=D//gcd(d,e);assert r>=P
            rng=np.random.default_rng(45102+100*idx+p)
            # All r actual rank-one pairs, not freely assigned abstract normals.
            X=rng.integers(p,size=(r,a),dtype=np.int64);Y=rng.integers(p,size=(r,b),dtype=np.int64)
            H=null((X[:,:,None]*Y[:,None,:]).reshape(r,a*b),p);assert H.shape[1]==D
            H3=H.reshape(a,b,D);K=[]
            # Check the entire all-r layout for small instances, period and prefix otherwise.
            N=r if r*d<=500 else P
            for i in range(N):
                A=np.concatenate([(H3*Y[i][None,:,None]).sum(axis=1),(H3*X[i][:,None,None]).sum(axis=0)],axis=0)%p
                k=null(A,p);assert k.shape[1]==d;K.append(k)
            full=verify_layout(K,P,D,d,L,e,q,h,p,rng);counts['full']+=1
            ms=[m for m in range(1,P) if m-cd(m*d,D)*L>0 and cd(m*d,D)*D>m*d]
            pref=verify_layout(K,max(ms),D,d,L,e,q,h,p,rng) if ms else None
            counts['prefix']+=int(pref is not None)
            allr=verify_layout(K,r,D,d,L,e,q,h,p,rng) if N==r else None
            counts['all_r']+=int(allr is not None)
            print(f'GF({p}) (a,b,d)={(a,b,d)} (L,e,u,q,h,B)={(L,e,u,q,h,B)} full={full} prefix={pref} all_r={allr}',flush=True)
    print('ALL_EXACT_LAYOUTS_VERIFIED',counts,flush=True)
if __name__=='__main__':main()
