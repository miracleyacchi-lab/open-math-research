import numpy as np

def rref(M,p):
    A=np.asarray(M,dtype=np.int64).copy()%p; r=0; piv=[]
    for j in range(A.shape[1]):
        ix=np.flatnonzero(A[r:,j]);
        if not len(ix):continue
        k=r+int(ix[0]); A[[r,k]]=A[[k,r]]; A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,p)%p
        inds=np.flatnonzero(A[:,j]); inds=inds[inds!=r]
        A[inds,j:]=(A[inds,j:]-A[inds,j,None]*A[r,None,j:])%p
        piv.append(j);r+=1
        if r==len(A):break
    return A,piv

def rank(M,p):return len(rref(M,p)[1])
def null(M,p):
    A,J=rref(M,p); K=[i for i in range(A.shape[1]) if i not in set(J)]
    N=np.zeros((A.shape[1],len(K)),dtype=np.int64); N[K,range(len(K))]=1; N[J,:]=-A[:len(J),K]%p
    assert not np.any(M@N%p);return N

def det(M,p):
    A=M.copy()%p;v=1
    for j in range(len(A)):
        ix=np.flatnonzero(A[j:,j]);
        if not len(ix):return 0
        k=j+int(ix[0]);
        if k!=j:A[[j,k]]=A[[k,j]];v=-v
        u=int(A[j,j]);v=v*u%p;A[j,j:]=A[j,j:]*pow(u,-1,p)%p
        A[j+1:,j:]=(A[j+1:,j:]-A[j+1:,j,None]*A[j,None,j:])%p
    return v%p

def complement(F,i,cluster,p):
    ids=[j for j in cluster if j!=i]; L=[F[i]]+[F[j] for j in ids];assert rank(L,p)==len(L)
    for e in np.eye(F.shape[1],dtype=np.int64):
        if rank(L+[e],p)>len(L):L.append(e)
    assert len(L)==F.shape[1];return L[1:]

def matrices(a,b,c,clusters,p,seed,r=None):
    rng=np.random.default_rng(seed);r=r or (a*b*c+a+b+c-3)//(a+b+c-2)
    X=rng.integers(0,p,(r,a),dtype=np.int64);U=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64);Z=rng.integers(0,p,(r,c),dtype=np.int64)
    parts=[];off=0
    for k in clusters:
        I=list(range(off,off+k));parts.append(I);X[I]=X[off];off+=k
    assert off<=r;U[off:]=0;parts.extend([[i] for i in range(off,r)])
    N=null((Y[:,:,None]*Z[:,None,:]).reshape(r,b*c)%p,p);H=N.shape[1];assert H==b*c-r
    NN=N.reshape(b,c,H);base=[];deriv=[];blocks=[]
    for I in parts:
        start=len(base)
        for i in I:
            for side,F,other in [(0,Y,Z),(1,Z,Y)]:
                for v in complement(F,i,I,p):
                    f=(np.einsum('i,j,ijh->h',v,other[i],NN) if side==0 else np.einsum('i,j,ijh->h',other[i],v,NN))%p
                    base.append(np.outer(X[i],f).reshape(-1)%p);deriv.append(np.outer(U[i],f).reshape(-1)%p)
        blocks.append((start,len(base)))
    return np.array(base),np.array(deriv),blocks,H,r,X,U,Y,Z

def normalized(B,D,blocks,p):
    R=[];J=[];P=[];defects=[]
    for lo,hi in blocks:
        b=B[lo:hi];d=D[lo:hi];piv=rref(b.T,p)[1];K=null(b.T,p).T;defects.append(len(K))
        Q=np.vstack([np.eye(len(b),dtype=np.int64)[piv],K]);assert rank(Q,p)==len(b)
        t=Q@b%p;u=Q@d%p;assert not np.any(t[len(piv):]);
        R.extend(t[:len(piv)]);J.extend(u[len(piv):]);P.append((t,u,len(piv),det(Q,p)))
    return np.vstack([R,J]) if len(J) else np.array(R),P,defects

def check(a,b,c,cs,p,seed=20261208):
    B,D,blocks,H,r,X,U,Y,Z=matrices(a,b,c,cs,p,seed)
    N,P,defects=normalized(B,D,blocks,p);q=sum(k*(k-1) for k in cs);n=a*H;L=b+c-2
    assert defects[:len(cs)]==[k*L-min(H,k*(b+c-k-1)) for k in cs]
    loc=[]
    for (lo,hi),k in zip(blocks,cs):
        local,_,_=normalized(B[lo:hi],D[lo:hi],[(0,hi-lo)],p)
        if k<=a and H>=L:
            assert rank(np.vstack([X[lo//L],U[lo//L+1:hi//L]-U[lo//L]]),p)==k
            assert rank(local,p)==k*L
        loc.append(rank(local,p))
    rb=rank(B,p);rn=rank(N,p);rt=rank(B+D,p)
    K=null(B.T,p).T;globaljet=rank(np.vstack([B,K@D%p]),p)
    assert rn<=globaljet<=rt if rt==n else rn<=globaljet # tau=1 can be exceptional
    if B.shape[0]==n:
        for tau in (0,1,2,7):
            Q=[];scale=1
            for t,u,z,f in P:
                Q.extend(np.vstack([(t[:z]+tau*u[:z])%p,u[z:]]));scale=scale*f%p
            # normalized blocks (different row ordering than N) exact determinant relation
            assert det(np.array(Q),p)*pow(tau,sum(defects),p)%p==scale*det((B+tau*D)%p,p)%p
    print(f'p={p} fmt={a}x{b}x{c} clusters={cs} cross={q} all_local={sum(defects)} special={rb}/{n} local_jet={rn}/{n} global_jet={globaljet}/{n} tau1={rt}/{n} isolated={loc}',flush=True)
    return rb,rn,globaljet,rt,n

if __name__=='__main__':
    for p in (1009,1013):
        for a,b,c,cs in [(5,6,6,[4]),(5,6,6,[5,5]),(5,6,6,[2,2]),(5,6,6,[3,3]),(5,6,6,[6]),(6,7,9,[5,5]),(3,5,5,[2]),(3,5,6,[2,3]),(4,5,6,[2,2,3]),(7,8,8,[4,4,4]),(7,8,8,[6,6])]:check(a,b,c,cs,p)
