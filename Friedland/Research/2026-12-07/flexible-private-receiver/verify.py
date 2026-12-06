import numpy as np
from math import gcd,lcm
from prior import params,layout,feasible,cd
from flexible import opt_layouts,ok
from hetero import mixed_balanced,projection_cap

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

def check(a,b,c,d,qs,p,seed):
    z=params(a,b,d);S,D,r,L,e,u,q,h,B1,B=z
    k=r-c;f=r-k*L;assert len(qs)==f and all(0<=Q<=q for Q in qs)
    assert all(Q==0 or L*u>=e for Q in qs)
    hlist=[d-e-Q*e for Q in qs];w=k-f-sum(qs);slack=k*D-r*d
    assert w*e-sum(hlist)==slack and slack>=0 and cd(a*b*c,S+c)==r
    rng=np.random.default_rng(seed)
    X=rng.integers(p,size=(r,a),dtype=np.int64);Y=rng.integers(p,size=(r,b),dtype=np.int64)
    H=null((X[:,:,None]*Y[:,None,:]).reshape(r,a*b),p);assert H.shape[1]==D
    H3=H.reshape(a,b,D);K=[]
    for i in range(r):
        A=np.concatenate([(H3*Y[i][None,:,None]).sum(axis=1),(H3*X[i][:,None,None]).sum(axis=0)%p],axis=0)%p
        N=null(A,p);assert N.shape[1]==d;K.append(N)
    src=[list(range(i*(L+1),(i+1)*(L+1))) for i in range(f)]
    start=f*(L+1);recv=[list(range(start+i*L,start+(i+1)*L)) for i in range(k-f)]
    assert start+(k-f)*L==r
    G=np.zeros((k,r),dtype=np.int64)
    for i,inds in enumerate(src):G[i,inds]=1
    for i,inds in enumerate(recv):G[f+i,inds]=1
    lambdas=[null(np.concatenate([K[i] for i in inds],axis=1).T,p).T for inds in recv]
    assert all(lam.shape==(e,D) for lam in lambdas)
    residues=[];pos=0;columns=np.cumsum([0]+hlist)
    for s,inds in enumerate(src):
        U=null(np.concatenate([K[i] for i in inds],axis=1),p);assert U.shape[1]==d-e
        assert all(rank(np.concatenate([K[i] for i in inds if i!=omit],axis=1),p)==L*d for omit in inds)
        A=[K[i]@U[j*d:(j+1)*d]%p for j,i in enumerate(inds)]
        E=[]
        for j in range(qs[s]):
            rec=pos+j;G[f+rec,inds[0]]=1;E.append(lambdas[rec]@A[0]%p)
        pos+=qs[s]
        T=null(np.concatenate(E,axis=0),p) if E else np.eye(d-e,dtype=np.int64)
        assert T.shape[1]==hlist[s];residues.append([x@T%p for x in A])
    J=np.zeros((w*e,sum(hlist)),dtype=np.int64)
    for j in range(w):
        rec=pos+j;lam=lambdas[rec]
        for s,inds in enumerate(src):
            coef=rng.integers(p,size=L+1,dtype=np.int64);G[f+rec,inds]=coef
            J[j*e:(j+1)*e,columns[s]:columns[s+1]]=sum(int(x)*(lam@A%p) for x,A in zip(coef,residues[s]))%p
    jr=rank(J,p);assert jr==sum(hlist) and rank(G,p)==k
    literal=None
    if r*d<=900:
        M=np.concatenate([(G[:,i,None,None]*K[i][None,:,:]).reshape(k*D,d)%p for i in range(r)],axis=1)
        literal=rank(M,p);assert literal==r*d
    return (a,b,c,r),f,dict((Q,qs.count(Q)) for Q in sorted(set(qs))),jr,literal

CASES=[(5,9,19,5,0),(5,10,25,4,0),(5,10,21,6,0),(8,10,39,7,0),
       (9,10,52,5,0),(8,18,74,11,2),(4,10,12,8,0),(14,16,123,13,0),
       (15,19,161,15,(2,1))]
if __name__=='__main__':
    n=lit=0
    for p in [1009,1013]:
        for idx,(a,b,c,d,choice) in enumerate(CASES):
            z=params(a,b,d);S,D,r,L,e,u,q,h,B1,B=z;k=r-c;f=r-k*L;g=lcm(gcd(r,a),gcd(r,b),gcd(r,c))
            old=layout(z,b,r,k,True);assert old is None or feasible(z,old,g)
            opts=opt_layouts(a,b,d,r,D,L,e,u,q,k)
            if isinstance(choice,tuple):
                Q,t=choice;qs=[Q]*(f-t)+[Q+1]*t
                assert all(ok(e,x,g) for x in opts)
                mix=mixed_balanced(a,b,d,r,D,L,e,u,q,k,g);assert mix is not None
                assert mix[0:2]==choice
            else:
                qs=[choice]*f;assert any(x[0]==choice and not ok(e,x,g) for x in opts)
            for j in range(5):
                try:res=check(a,b,c,d,qs,p,3861+100*idx+j);break
                except AssertionError:
                    if j==4:raise
            print('GF',p,res,'attempt',j+1,flush=True);n+=1;lit+=res[-1] is not None
    print('ALL_TRIANGULAR_CERTIFICATES',n,'LITERAL_GALE',lit,flush=True)
