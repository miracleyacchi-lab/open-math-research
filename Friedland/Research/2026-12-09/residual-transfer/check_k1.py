"""Exact positive-residue k=1 certificates for 4<=t<=T, excluding d=1.
No rank-dependent sampling. Requires numpy and optionally numba for speed.
Every block uses the SAME radial pairs.
"""
import sys, hashlib, json
import numpy as np
try:
    from numba import njit
except ImportError:
    def njit(f): return f

@njit
def eliminate(A,p):
    A=A.copy()%p
    m,n=A.shape; k=0; piv=np.empty(min(m,n),np.int64)
    for j in range(n):
        i=k
        while i<m and A[i,j]==0:i+=1
        if i==m:continue
        for z in range(j,n):A[k,z],A[i,z]=A[i,z],A[k,z]
        s0,s1=0,1;u0,u1=p,A[k,j]
        while u1:
            q=u0//u1;u0,u1=u1,u0-q*u1;s0,s1=s1,s0-q*s1
        assert u0==1
        u=s0%p
        for z in range(j,n):A[k,z]=A[k,z]*u%p
        for i in range(m):
            if i==k or A[i,j]==0:continue
            v=A[i,j]; A[i,j]=0
            for z in range(j+1,n):A[i,z]=(A[i,z]-v*A[k,z])%p
        piv[k]=j;k+=1
        if k==m:break
    return A,piv[:k]

def nullspace(A,p):
    A=np.asarray(A,dtype=np.int64)%p
    M,piv=eliminate(A,p);n=M.shape[1];free=np.setdiff1d(np.arange(n),piv)
    K=np.zeros((n,len(free)),np.int64);K[free,np.arange(len(free))]=1
    K[piv]=(-M[:len(piv),free])%p
    assert not np.any(A@K%p)
    return K

def rank(A,p):return len(eliminate(np.asarray(A,dtype=np.int64)%p,p)[1])

def array(key,shape):
    return np.array([1+int.from_bytes(hashlib.sha256((key+':'+str(i)).encode()).digest()[:8],'big')%997 for i in range(np.prod(shape))],np.int64).reshape(shape)

def cases(T):
    for t in range(4,T+1):
        for a in range(t+1,2*t):
            for b in range(a,(t*(a-2)+2)//(a-t)+1):
                L=a+b-2
                for d in ((2,) if t%2==0 else (2,3)):
                    z=2*a*b-t*L-2-d
                    if z%t:continue
                    c=z//t
                    if not b<=c<=(a-1)*(b-1):continue
                    D=L+c;r=(a*b*c+D-1)//D
                    q,R=divmod(r,c);eta=c%2;p=(c-3*eta)//2;eps=2*R//c;k=R-p*eps
                    if 2*q+eps!=t or k!=1:continue
                    assert (not eta or (eps==0 and t%2==0 and d==2))
                    yield (a,b,c,r,t,d)

def verify(a,b,c,r,t,d,prime):
    key='friedland-k1-high-own-v1:'+':'.join(map(str,(a,b,c,r,t,d)))
    y=array(key+':y',(r,a));z=array(key+':z',(r,b));n=a*b
    pairs=np.einsum('ia,ib->iab',y,z).reshape(r,n)
    V=nullspace(pairs,prime);H=V.shape[1];assert H==n-r
    mats=V.reshape(a,b,H)
    G=[np.concatenate([np.einsum('abh,b->ah',mats,z[i]),np.einsum('abh,a->bh',mats,y[i])],axis=0)%prime for i in range(r)]
    dims=[];M=[];off=0;xs=[];mixed=[]
    blocks=[(2,t)]*((c-3*(c%2))//2)+([(3,3*(t//2))] if c%2 else [])
    for i,(w,own) in enumerate(blocks):
        X=(np.stack([np.ones(own,np.int64),np.arange(1,own+1,dtype=np.int64)],axis=1) if w==2 else array(key+':x:'+str(i),(own,w)));x=array(key+':mixed:'+str(i),(w,))
        N=np.concatenate([np.concatenate([X[j,h]*G[off+j]%prime for h in range(w)],axis=1) for j in range(own)],axis=0)
        K=nullspace(N,prime);res=K.shape[1];assert res==(d if w==2 else 3),(a,b,c,prime,i,res)
        F=np.einsum('w,whd->hd',x,K.reshape(w,H,res))%prime
        M.append(G[-1]@F%prime);dims.append(res);off+=own;xs.append(X.tolist());mixed.append(x.tolist())
    assert off==r-1
    R=rank(np.concatenate(M,axis=1),prime);assert R==sum(dims),(a,b,c,prime,R,sum(dims))
    return dict(format=[a,b,c],r=r,t=t,d=d,prime=prime,radial_rank=r,blocks=len(blocks),residual_total=sum(dims),mixed_rank=R,full_rank=a*b*c,factors_sha256=hashlib.sha256(json.dumps([y.tolist(),z.tolist(),xs,mixed],separators=(',',':')).encode()).hexdigest())

if __name__=='__main__':
    T=int(sys.argv[1]) if len(sys.argv)>1 else 8
    C=list(cases(T));print('CASES',len(C),'T',T,flush=True)
    for C0 in C:
        for prime in (1009,1013):print(json.dumps(verify(*C0,prime)),flush=True)
    print('PASS',2*len(C),flush=True)
