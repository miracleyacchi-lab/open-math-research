"""Exact finite-field tests of polynomial interpolation and its factorized map."""
import numpy as np
from numba import njit

@njit(cache=True)
def rr(A,p,inv,full=True):
    A=A.copy()%p;m,n=A.shape;k=0;piv=np.empty(min(m,n),np.int64)
    for j in range(n):
        if k==m:break
        i=k
        while i<m and A[i,j]==0:i+=1
        if i==m:continue
        for u in range(n): A[i,u],A[k,u]=A[k,u],A[i,u]
        v=inv[A[k,j]]
        for u in range(j,n):A[k,u]=A[k,u]*v%p
        for i in range(0 if full else k+1,m):
            if i!=k and A[i,j]:
                v=A[i,j]
                for u in range(j,n):A[i,u]=(A[i,u]-v*A[k,u])%p
        piv[k]=j;k+=1
    return A,piv[:k]

def rank(A,p,iv):return len(rr(A,p,iv,False)[1])
def null(A,p,iv):
    R,P=rr(A,p,iv);F=[i for i in range(A.shape[1]) if i not in set(P)]
    K=np.zeros((A.shape[1],len(F)),np.int64);K[F,np.arange(len(F))]=1;K[P,:]=-R[:len(P),F]%p
    return K

def ev(P,t,p):
    E=np.zeros(P.shape[1:],np.int64)
    for H in P[::-1]:E=(t*E+H)%p
    return E

def module(U,T,d,p,iv):
    P=np.zeros((len(T)+1,d,d),np.int64);P[0]=np.eye(d,dtype=np.int64);deg=np.zeros(d,np.int64)
    for u,t in zip(U,T):
        E=u@ev(P[:deg.max()+1],t,p)%p;order=np.argsort(deg,kind='stable');piv=[]
        for k,j in enumerate(order):
            nz=np.flatnonzero(E[:,j])
            if not len(nz):continue
            i=nz[0];v=iv[E[i,j]];E[:,j]=E[:,j]*v%p;P[:deg[j]+1,:,j]=P[:deg[j]+1,:,j]*v%p
            for l in order[k+1:]:
                v=E[i,l]
                if v:E[:,l]=(E[:,l]-v*E[:,j])%p;P[:deg[j]+1,:,l]=(P[:deg[j]+1,:,l]-v*P[:deg[j]+1,:,j])%p
            piv.append(j)
        assert len(piv)==len(u)
        for j in piv:
            n=deg[j];old=P[:n+1,:,j].copy();P[:n+2,:,j]=0;P[:n+1,:,j]=-t*old%p;P[1:n+2,:,j]=(P[1:n+2,:,j]+old)%p;deg[j]+=1
    P=P[:deg.max()+1]
    assert rank(np.column_stack([P[deg[j],:,j] for j in range(d)]),p,iv)==d
    assert deg.sum()==sum(map(len,U))
    for u,t in zip(U,T):assert not np.any(u@ev(P,t,p)%p)
    return P,deg

def div(f,t,p):
    if len(f)==1:assert f[0]%p==0;return np.zeros(0,np.int64)
    q=np.zeros(len(f)-1,np.int64);q[-1]=f[-1]
    for i in range(len(q)-2,-1,-1):q[i]=(f[i+1]+t*q[i+1])%p
    assert (f[0]+t*q[0])%p==0
    return q

def test(a,b,r,p):
    rng=np.random.default_rng(5271+a*10000+b*100+r);iv=np.array([0]+[pow(i,-1,p) for i in range(1,p)],np.int64)
    X=rng.integers(1,p,(r,a),dtype=np.int64);Y=rng.integers(1,p,(r,b),dtype=np.int64);T=rng.choice(np.arange(p,dtype=np.int64),r,replace=False)
    A=np.eye(a,dtype=np.int64);B=np.eye(b,dtype=np.int64)
    V=null(np.einsum('ri,rj->rij',X,Y).reshape(r,a*b),p,iv);d=a*b-r;s=a+b-2;assert V.shape[1]==d
    U=[]
    for x,y in zip(X,Y):
        H=np.concatenate([np.einsum('i,lj->lij',x,B).reshape(b,a*b),np.einsum('li,j->lij',A,y).reshape(a,a*b)])@V%p
        R,P=rr(H,p,iv);assert len(P)==s;U.append(R[:s])
    P,deg=module(U,T,d,p,iv);F,fd=module([x[None,:] for x in X],T,a,p,iv);G,gd=module([y[None,:] for y in Y],T,b,p,iv)
    assert sorted(fd)==[r//a]*(a-r%a)+[r//a+1]*(r%a);assert sorted(gd)==[r//b]*(b-r%b)+[r//b+1]*(r%b)
    L=[[div(F[:fd[j]+1,:,j]@x%p,t,p) for j in range(a)] for x,t in zip(X,T)]
    M=[[div(G[:gd[k]+1,:,k]@y%p,t,p) for k in range(b)] for y,t in zip(Y,T)]
    lo=r*s//d;hi=(r*s+d-1)//d;balanced=int(deg.min())==lo and int(deg.max())==hi
    hist={int(k):int((deg==k).sum()) for k in np.unique(deg)}
    print('SPLIT',a,b,r,p,'degree_hist',hist,'expected_range',(lo,hi),'BALANCED' if balanced else 'UNBALANCED',flush=True)
    for c in sorted(set([lo,hi])):
        if c<3:continue
        Z=np.array([[pow(int(t),k,p) for k in range(c)] for t in T],np.int64)
        R=np.concatenate([np.einsum('ij,k->ikj',u,z).reshape(s,c*d) for u,z in zip(U,Z)])%p
        co=int(np.maximum(c-deg,0).sum());assert c*d-rank(R,p,iv)==co
        cols=[]
        for j in range(a):
            for k in range(b):
                for off in range(max(0,c-int(fd[j])-int(gd[k]))):
                    H=np.zeros((r,c-2),np.int64)
                    for i,(l,m) in enumerate(zip(L,M)):
                        if len(l[j]) and len(m[k]):
                            v=np.convolve(l[j],m[k])%p;H[i,off:off+len(v)]=v
                    cols.append(H.ravel())
        n=len(cols);fr=rank(np.column_stack(cols),p,iv) if n else 0;assert n-fr==co
        # independent original Jacobian at the critical width, for moderate sizes
        literal=None
        if a*b*c<=1000:
            C=np.eye(c,dtype=np.int64);J=[]
            for x,y,z in zip(X,Y,Z):
                J.extend([np.einsum('li,j,k->lijk',A,y,z).reshape(a,-1),np.einsum('i,lj,k->lijk',x,B,z).reshape(b,-1),np.einsum('i,j,lk->lijk',x,y,C).reshape(c,-1)])
            literal=rank(np.concatenate(J)%p,p,iv);assert literal==a*b*c-co
        print('CHECK',a,b,c,r,p,'corank',co,'factorized',n,fr,'literal',literal,flush=True)
    return balanced

if __name__=='__main__':
    cases=[(3,3,4),(3,5,7),(4,4,7),(4,5,9),(5,6,11),(5,7,13),(5,8,17),(6,7,17),(7,8,19),(7,9,23),(8,9,29),(6,8,19)]
    n=k=0
    for a,b,r in cases:
        for p in (1009,1013):k+=test(a,b,r,p);n+=1
    print('SUMMARY',n,k,'UNBALANCED',n-k,flush=True)
