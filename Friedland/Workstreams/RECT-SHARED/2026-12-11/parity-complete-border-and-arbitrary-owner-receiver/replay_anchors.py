"""Compact consolidation of executed exact GF1009 anchor verifier."""
import numpy as np
def expected(a,b,c): return (a*b*c+a+b+c-3)//(a+b+c-2)
def anchors(a,s):
    T=max(a,(a*((a-2)**2-s*s)+1)//2)
    return [b for b in range(a,T+2) if b<a+2 or expected(a,b,b+s)<expected(a,b-2,b-2+s)+a]
def full_tangent(a,b,c,pts,p):
    A=np.eye(a,dtype=np.int64); B=np.eye(b,dtype=np.int64); C=np.eye(c,dtype=np.int64)
    cols=[]
    def k(x,y,z): return np.einsum('i,j,k->ijk',x,y,z).reshape(-1)%p
    for x,y,z in pts:
        cols.extend(k(u,y,z) for u in A); cols.extend(k(x,v,z) for v in B); cols.extend(k(x,y,w) for w in C)
    return np.stack(cols,axis=1)
def pivots_panel(panel,p):
    B=np.array(panel,dtype=np.int64,copy=True)%p
    h,w=B.shape; ids=np.arange(h); cs=[]; k=0
    for j in range(w):
        if k==h: break
        nz=np.flatnonzero(B[k:,j])
        if not len(nz): continue
        i=k+int(nz[0]); B[[i,k]]=B[[k,i]]; ids[[i,k]]=ids[[k,i]]
        B[k,j:]=B[k,j:]*pow(int(B[k,j]),-1,p)%p
        B[k+1:,j:]=(B[k+1:,j:]-B[k+1:,j,None]*B[k,j:])%p
        cs.append(j); k+=1
    return ids[:k],np.asarray(cs,dtype=np.int64)
def invmod(A,p):
    n=A.shape[0]; B=np.concatenate([A,np.eye(n,dtype=np.int64)],axis=1)%p
    for i in range(n):
        nz=np.flatnonzero(B[i:,i]); assert len(nz)
        j=i+int(nz[0]); B[[i,j]]=B[[j,i]]
        B[i]=B[i]*pow(int(B[i,i]),-1,p)%p
        z=B[:,i].copy(); z[i]=0; B=(B-z[:,None]*B[i])%p
    assert np.array_equal(B[:,:n],np.eye(n,dtype=np.int64))
    return B[:,n:]
def mm(A,B,p):
    assert A.shape[1]==B.shape[0] and (p-1)**2*A.shape[1]<2**53
    return (A.astype(np.float64)@B.astype(np.float64)).astype(np.int64)%p
def rank_fast(A,p,block=96):
    A=np.asarray(A,dtype=np.int64)%p; r=0
    while A.shape[0] and A.shape[1]:
        h,w=A.shape; s=min(block,w); pr,pc=pivots_panel(A[:,:s],p); k=len(pr)
        if not k: A=A[:,s:]; continue
        r+=k
        if k==h or s==w: return r
        mask=np.ones(h,dtype=bool); mask[pr]=False; other=np.flatnonzero(mask)
        P=A[np.ix_(pr,pc)]; R=A[np.ix_(other,pc)]; Q=A[pr,s:]; S=A[other,s:]
        A=(S-mm(mm(R,invmod(P,p),p),Q,p))%p
    return r
if __name__=='__main__':
    count=0
    for a in (4,5,6):
        for s in range(1,a-2):
            print('ANCHORS',a,s,anchors(a,s),flush=True)
            for b in anchors(a,s):
                c=b+s;r=expected(a,b,c);seed=20261211+a*100000+b*100+s;p=1009
                rng=np.random.default_rng(seed)
                pts=[tuple(rng.integers(1,p,size=z,dtype=np.int64) for z in (a,b,c)) for _ in range(r)]
                A=full_tangent(a,b,c,pts,p);rr=rank_fast(A,p)
                print('RANK',a,b,c,r,p,seed,rr,a*b*c,flush=True)
                assert rr==a*b*c;count+=1
    assert count==17
