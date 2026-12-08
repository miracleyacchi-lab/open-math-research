"""Exact certificates for q=1, k=1, positive residual: a>=5 and (4,8,10).
No rank-dependent sampling. Python 3 + numpy. All factors shared by every block.
"""
import hashlib, json
import numpy as np

def factors(a,b,c,r):
    # A portable deterministic sequence, independent of numpy's random versions.
    def v(kind,i,j):
        s=f'friedland-k1-q1-v1:{a}:{b}:{c}:{r}:{kind}:{i}:{j}'
        return 1+int.from_bytes(hashlib.sha256(s.encode()).digest()[:8],'big')%997
    y=np.array([[v('y',i,j) for j in range(a)] for i in range(r)], dtype=np.int64)
    z=np.array([[v('z',i,j) for j in range(b)] for i in range(r)], dtype=np.int64)
    return y,z

def rref(A,p):
    A=np.array(A,dtype=np.int64,copy=True)%p; h,w=A.shape;k=0; piv=[]
    for j in range(w):
        hits=np.flatnonzero(A[k:,j])
        if not len(hits): continue
        i=k+int(hits[0]); A[[i,k]]=A[[k,i]]
        A[k]=A[k]*pow(int(A[k,j]),-1,p)%p
        mult=A[:,j].copy();mult[k]=0
        A=(A-mult[:,None]*A[k])%p
        piv.append(j);k+=1
        if k==h:break
    return A,piv

def nullspace(A,p):
    M,piv=rref(A,p); n=M.shape[1]; free=[j for j in range(n) if j not in set(piv)]
    K=np.zeros((n,len(free)),dtype=np.int64)
    if free:
        K[free,np.arange(len(free))]=1
        K[piv,:]=(-M[:len(piv),free])%p
    assert not np.any(np.asarray(A,dtype=np.int64)@K%p)
    return K

def rank(A,p):return len(rref(A,p)[1])

def cases():
    for a in range(5,9):
        for b in range(a,(9*a-13)//(2*a-9)+1):
            for d in (1,2,3):
                n=(2*a-3)*b-3*a+4-d
                if n%3:continue
                c=n//3
                if c%2 or not b<=c<=(a-1)*(b-1):continue
                D=a+b+c-2;r=(a*b*c+D-1)//D
                if r==3*(c//2)+1 and a+b-2-(c//2)*d>=0:
                    yield a,b,c,r,d

def verify(a,b,c,r,d,p):
    assert c%2==0 and r==3*(c//2)+1
    y,z=factors(a,b,c,r); n=a*b
    # The same first-arm evaluations are imposed in every plane.
    pairs=np.einsum('ia,ib->iab',y,z).reshape(r,n)
    V=nullspace(pairs,p);H=V.shape[1];assert H==n-r
    # Each F in V vanishes at all shared pairs. Gradient maps use both arms.
    mats=V.reshape(a,b,H)
    G=[]
    for i in range(r):
        G.append(np.concatenate([np.einsum('abh,b->ah',mats,z[i]),np.einsum('abh,a->bh',mats,y[i])],axis=0)%p)
    # Three pure directions e0,e1,e0+e1 in each 2-plane.
    gradients=[]; dims=[]
    for j in range(c//2):
        U,W,T=G[3*j:3*j+3]
        N=np.concatenate([np.concatenate([U,np.zeros_like(U)],axis=1),np.concatenate([np.zeros_like(W),W],axis=1),np.concatenate([T,T],axis=1)],axis=0)
        K=nullspace(N,p);dims.append(K.shape[1]);assert K.shape[1]==d
        # Mixed point has component (1,2) in EVERY plane. Both long arms use label r-1.
        gradients.append(G[-1]@((K[:H]+2*K[H:])%p)%p)
    M=np.concatenate(gradients,axis=1); R=rank(M,p)
    assert R==sum(dims),(a,b,c,p,R,sum(dims))
    return dict(format=[a,b,c],r=r,prime=p,radial_rank=r,residual_per_plane=d,planes=c//2,residual_total=sum(dims),mixed_rank=R,full_rank=a*b*c,factors_sha256=hashlib.sha256(json.dumps([y.tolist(),z.tolist()],separators=(',',':')).encode()).hexdigest())

def verify_singleton(p):
    a,b,c,r=3,4,5,6
    y,z=factors(a,b,c,r)
    V=nullspace(np.einsum('ia,ib->iab',y,z).reshape(r,a*b),p)
    H=V.shape[1];assert H==a*b-r
    mats=V.reshape(a,b,H)
    G=[np.concatenate([np.einsum('abh,b->ah',mats,z[i]),np.einsum('abh,a->bh',mats,y[i])],axis=0)%p for i in range(r)]
    K=[nullspace(G[i],p) for i in range(c)]
    assert all(k.shape[1]==1 for k in K)
    M=np.concatenate([G[-1]@k%p for k in K],axis=1)
    assert rank(M,p)==c
    return dict(format=[a,b,c],r=r,prime=p,radial_rank=r,residual_per_singleton=1,residual_total=c,mixed_rank=c,full_rank=a*b*c,factors_sha256=hashlib.sha256(json.dumps([y.tolist(),z.tolist()],separators=(',',':')).encode()).hexdigest())

if __name__=='__main__':
    out=[]
    for a,b,c,r,d in [(4,8,10,16,2),*cases()]:
        for p in (1009,1013):
            rec=verify(a,b,c,r,d,p);print(json.dumps(rec),flush=True);out.append(rec)
    for p in (1009,1013):
        rec=verify_singleton(p);print(json.dumps(rec),flush=True);out.append(rec)
    assert len(out)==22
