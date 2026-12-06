import numpy as np
from math import gcd,lcm
from scan import params,cap,prefix_cap

def rref(A,p,full=True):
    A=np.array(A,dtype=np.int64,copy=True)%p
    m,n=A.shape; piv=[]; k=0
    for j in range(n):
        if k==m:break
        nz=np.flatnonzero(A[k:,j])
        if not len(nz):continue
        i=k+nz[0];A[[k,i]]=A[[i,k]]
        A[k,j:]=A[k,j:]*pow(int(A[k,j]),-1,p)%p
        start=0 if full else k+1;col=A[start:,j].copy()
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

def check(a,b,c,d,Q,p,seed):
    S,D,r,L,e,u,qmax,B=params(a,b,d);k=r-c;f=r-k*L;h=d-e-Q*e;w=k-f*(Q+1);V=(b-L-1)//L-Q
    assert (a*b*c+S+c-1)//(S+c)==r and 0<=Q<=qmax and f*h<=w*e
    gd=lcm(gcd(r,a),gcd(r,b),gcd(r,c));old=cap(f,w,h,e,V,B);new=prefix_cap(f,w,h,e,V,B)
    assert new<gd
    assert all(cap(f,k-f*(q+1),d-e-q*e,e,(b-L-1)//L-q,B)>=gd for q in range(qmax+1))
    rng=np.random.default_rng(seed)
    X=rng.integers(p,size=(r,a),dtype=np.int64);Y=rng.integers(p,size=(r,b),dtype=np.int64)
    H=null((X[:,:,None]*Y[:,None,:]).reshape(r,a*b),p);assert H.shape[1]==D
    H3=H.reshape(a,b,D);K=[]
    for i in range(r):
        A=np.concatenate([(H3*Y[i][None,:,None]).sum(axis=1),(H3*X[i][:,None,None]).sum(axis=0)],axis=0)%p
        N=null(A,p);assert N.shape[1]==d;K.append(N)
    src=[list(range(i*(L+1),(i+1)*(L+1))) for i in range(f)]
    start=f*(L+1);recv=[list(range(start+i*L,start+(i+1)*L)) for i in range(k-f)]
    assert start+(k-f)*L==r
    G=np.zeros((k,r),dtype=np.int64)
    for i,inds in enumerate(src):G[i,inds]=1
    for i,inds in enumerate(recv):G[f+i,inds]=1
    lambdas=[null(np.concatenate([K[i] for i in inds],axis=1).T,p).T for inds in recv]
    assert all(lam.shape==(e,D) for lam in lambdas)
    residues=[]
    for s,inds in enumerate(src):
        U=null(np.concatenate([K[i] for i in inds],axis=1),p);assert U.shape[1]==d-e
        assert all(rank(np.concatenate([K[i] for i in inds if i!=omit],axis=1),p)==L*d for omit in inds)
        A=[K[i]@U[j*d:(j+1)*d]%p for j,i in enumerate(inds)]
        E=[]
        for j in range(Q):
            rec=s*Q+j;G[f+rec,inds[0]]=1;E.append(lambdas[rec]@A[0]%p)
        T=null(np.concatenate(E,axis=0),p) if E else np.eye(d-e,dtype=np.int64)
        assert T.shape[1]==h;residues.append([x@T%p for x in A])
    J=np.zeros((w*e,f*h),dtype=np.int64)
    for j in range(w):
        rec=f*Q+j;lam=lambdas[rec]
        for s,inds in enumerate(src):
            coef=rng.integers(p,size=L+1,dtype=np.int64);G[f+rec,inds]=coef
            J[j*e:(j+1)*e,s*h:(s+1)*h]=sum(int(x)*(lam@A%p) for x,A in zip(coef,residues[s]))%p
    jr=rank(J,p);assert jr==f*h and rank(G,p)==k
    # Verify every subrectangle used by the induction; the finite field samples
    # are not claimed to have the generic rank in every possible parameter choice.
    U={};R={};npre=0
    for i in range(max(0,f-3),f+1):
      for j in range(max(0,w-3),w+1):
        cc=U.get((i-1,j));row=U.get((i,j-1));cr=max(0,(i-1)*h-(j-1)*e) if cc is not None and row is not None else None
        U[i,j]=cap(i,j,h,e,V,B,cc,row,cr)
        R[i,j]=i*h-rank(J[:j*e,:i*h],p)
        assert R[i,j]<=U[i,j],(i,j,R[i,j],U[i,j]);npre+=1
        if cc is not None and row is not None:
            assert R[i,j]<=R[i-1,j]+R[i,j-1]-R[i-1,j-1]
    literal=None
    if r*d<=1000:
        M=np.concatenate([(G[:,i,None,None]*K[i][None,:,:]).reshape(k*D,d)%p for i in range(r)],axis=1)
        literal=rank(M,p);assert literal==r*d
    return (a,b,c,r),Q,(f,h,w,e,V),old,new,gd,jr,literal,npre

CASES=[(4,24,41,11,0),(5,13,25,9,0),(5,21,50,10,1),(6,12,34,7,0),(8,10,42,6,0),(6,18,44,14,0),(5,29,48,26,0),(7,22,72,15,0)]
if __name__=='__main__':
    n=lit=pre=0
    for p in [1009,1013]:
      for idx,(a,b,c,d,Q) in enumerate(CASES):
        for j in range(5):
          try:res=check(a,b,c,d,Q,p,18721+100*idx+j);break
          except AssertionError:
            if j==4:raise
        print('GF',p,res,'attempt',j+1,flush=True);n+=1;lit+=res[-2] is not None;pre+=res[-1]
    print('ALL_TRIANGULAR_CERTIFICATES',n,'LITERAL_GALE',lit,'PREFIX_RANKS',pre,flush=True)
