import numpy as np
from verify import null,rank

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
    # Include actual long vectors of every other cluster member, then complete.
    ids=[j for j in cluster if j!=i];L=[F[i]]+[F[j] for j in ids];assert rank(L,p)==len(L)
    for e in np.eye(F.shape[1],dtype=np.int64):
        if rank(L+[e],p)>len(L):L.append(e)
    assert len(L)==F.shape[1];return L[1:],ids

def run(a,b,c,clusters,p,seed=20261208):
    rng=np.random.default_rng(seed);r=(a*b*c+a+b+c-3)//(a+b+c-2)
    X=rng.integers(0,p,(r,a),dtype=np.int64);U=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64);Z=rng.integers(0,p,(r,c),dtype=np.int64)
    assert sum(clusters)<=r;parts=[];off=0
    for k in clusters:
        I=list(range(off,off+k));parts.append(I);X[I]=X[off];off+=k
    U[off:]=0
    parts.extend([[i] for i in range(off,r)])
    N=null((Y[:,:,None]*Z[:,None,:]).reshape(r,b*c)%p,p);H=N.shape[1];assert H==b*c-r
    NN=N.reshape(b,c,H);base=[];deriv=[];cross={};pairs=[]
    for I in parts:
        for i in I:
            for side,F,other in [(0,Y,Z),(1,Z,Y)]:
                L,ids=complement(F,i,I,p)
                for j,v in enumerate(L):
                    f=(np.einsum('i,j,ijh->h',v,other[i],NN) if side==0 else np.einsum('i,j,ijh->h',other[i],v,NN))%p
                    if j<len(ids):cross[(side,i,ids[j])]=len(base)
                    base.append(np.outer(X[i],f).reshape(-1)%p);deriv.append(np.outer(U[i],f).reshape(-1)%p)
        for i in I:
            for j in I:
                if i!=j:pairs.append((cross[(0,j,i)],cross[(1,i,j)]))
    B=np.array(base);D=np.array(deriv);assert len(set(i for i,j in pairs))==len(pairs);assert not set(i for i,j in pairs)&set(j for i,j in pairs)
    for i,j in pairs:assert np.array_equal(B[i],B[j])
    def norm(tau):
        A=(B+tau*D)%p
        for i,j in pairs:A[i]=(D[i]-D[j])%p
        return A
    q=len(pairs);n=a*H;rp=rank(B,p);rj=rank(norm(0),p);r1=rank(B+D,p)
    if len(B)==n:
        for tau in [0,1,2,3,7,11]:assert det((B+tau*D)%p,p)==pow(tau,q,p)*det(norm(tau),p)%p
        status=f'identity=6/6 leading={det(norm(0),p)}'
    else:status='rectangular'
    print(f'p={p} fmt={(a,b,c)} r={r} clusters={clusters} q={q} special={rp}/{n} jet={rj}/{n} tau1={r1}/{n} {status}',flush=True)

if __name__=='__main__':
    for p in [1009,1013]:
        for a,b,c,cs in [(5,6,6,[2,2]),(5,6,6,[3]),(5,6,6,[4]),(5,6,6,[3,3]),(5,6,6,[5,5]),(3,5,5,[2]),(3,5,6,[2,3]),(4,5,6,[2,2,3]),(6,7,9,[3,3])]:run(a,b,c,cs,p)
