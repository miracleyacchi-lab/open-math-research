"""Exact modular tests of q=1 matched-line reduction; no inference from failed tests."""
import numpy as np
from numba import njit
from math import ceil

@njit
def mpow(a,b,p):
    s=1
    while b:
        if b&1:s=s*a%p
        a=a*a%p;b//=2
    return s
@njit
def rref(A,p):
    A=A.copy()%p; m,n=A.shape; piv=[];k=0
    for j in range(n):
        if k==m:break
        i=k
        while i<m and A[i,j]==0:i+=1
        if i==m:continue
        for l in range(j,n):A[k,l],A[i,l]=A[i,l],A[k,l]
        z=mpow(A[k,j],p-2,p)
        for l in range(j,n):A[k,l]=A[k,l]*z%p
        for i in range(m):
            if i!=k and A[i,j]:
                z=A[i,j]
                for l in range(j,n):A[i,l]=(A[i,l]-z*A[k,l])%p
        piv.append(j);k+=1
    return A,piv

def rank(A,p):return len(rref(np.asarray(A,dtype=np.int64),p)[1])
def null(A,p):
    A=np.asarray(A,dtype=np.int64);R,P=rref(A,p);n=A.shape[1];F=[i for i in range(n) if i not in P]
    N=np.zeros((len(F),n),np.int64);N[np.arange(len(F)),F]=1
    if P:N[:,P]=-R[:len(P),F].T%p
    return N

def pairs(X,Y):return (X[:,:,None]*Y[:,None,:]).reshape(len(X),-1)
def tangent(x,y):
    u,v=len(x),len(y)
    return np.vstack(((np.eye(u,dtype=np.int64)[:,:,None]*y[None,None,:]).reshape(u,-1),(x[None,:,None]*np.eye(v,dtype=np.int64)[:,None,:]).reshape(v,-1)))
def data(X,Y,p):
    r,u=X.shape;v=Y.shape[1];Q=null(pairs(X,Y),p)
    T=[Q@tangent(x,y).T%p for x,y in zip(X,Y)]
    return Q,T

def original(X,Y,Z,p):
    r,n=Z.shape;u=X.shape[1];v=Y.shape[1];I=np.eye(n,dtype=np.int64);J=np.eye(u,dtype=np.int64);K=np.eye(v,dtype=np.int64)
    cols=[]
    for x,y,z in zip(X,Y,Z):
        cols.extend([(I[:,:,None,None]*x[None,None,:,None]*y[None,None,None,:]).reshape(n,-1),(z[None,:,None,None]*J[:,None,:,None]*y[None,None,None,:]).reshape(u,-1),(z[None,:,None,None]*x[None,None,:,None]*K[:,None,None,:]).reshape(v,-1)])
    return rank(np.vstack(cols),p)

def constrained(u,v,p,rng):
    a,b=u-2,v-2;r=a*b+1
    X=rng.integers(1,p,(r,u));Y=rng.integers(1,p,(r,v))
    # target endpoints 0,1; donor j 2,3; donor k 4,5; B count outside j is b-1.
    B=[1,2,3,4,5]+list(range(6,6+b-4));C=[i for i in range(r) if i not in B]
    X[B,0]=0;Y[B,0]=0;X[C,1]=0;Y[C,1]=0
    Y[2:4,1]=0;X[4:6,1]=0
    Q,T=data(X,Y,p);assert len(Q)==2*(u+v-2)-1
    L1=null(np.hstack((T[2],T[3])).T,p);L2=null(np.hstack((T[4],T[5])).T,p)
    assert len(L1)==len(L2)==1
    H1=(L1@Q%p).reshape(u,v);H2=(L2@Q%p).reshape(u,v)
    assert H1[0,1] and H2[1,0] and np.count_nonzero(H1)==np.count_nonzero(H2)==1
    C0=Q@(np.stack((np.outer(X[0],Y[1]).ravel(),np.outer(X[1],Y[0]).ravel())).T%p)%p
    assert rank(np.vstack((L1,L2))@C0%p,p)==2

def case(n,u,v,t,d,p,rng,lit=False):
    r=n+t;S=u+v-2;k=n-t;m=(d+1)//2
    X=rng.integers(1,p,(r,u));Y=rng.integers(1,p,(r,v));Q,T=data(X,Y,p)
    assert len(Q)==2*S-1
    K=[null(T[h].T,p) for h in range(n)];assert all(len(Kh)==d for Kh in K)
    L=[null(np.hstack((T[i],T[n+i])).T,p) for i in range(t)];assert all(len(Li)==1 for Li in L)
    C=[Q@(np.stack((np.outer(X[i],Y[n+i]).ravel(),np.outer(X[n+i],Y[i]).ravel())).T%p)%p for i in range(t)]
    assert all(rank(Ci,p)==2 for Ci in C)
    H=np.array([[ (Li@Cj%p)[0] for Cj in C] for Li in L],dtype=np.int64)
    assert all(np.all(H[i,i]==0) for i in range(t))
    # Check every local direction; bad specializations need not contradict genericity.
    nonzero=0;distinct=0;bad=0
    for a in range(t):
        for i in range(t):
            if i==a:continue
            nonzero+=int(np.any(H[i,a]))
            for j in range(i+1,t):
                if j==a:continue
                z=(int(H[i,a,0])*int(H[j,a,1])-int(H[i,a,1])*int(H[j,a,0]))%p
                distinct+=int(z!=0);bad+=int(z==0)
    assert nonzero==t*(t-1)
    # Disjoint mark sets of ceil(d/2) per unmatched row. Work in W'=direct sum C_i*.
    B=np.zeros((k*d,2*t),np.int64);Z=np.zeros((r,n),np.int64);Z[:n]=np.eye(n,dtype=np.int64);Z[n:,:t]=np.eye(t,dtype=np.int64)
    for j in range(k):
        h=t+j;inds=range(j*m,(j+1)*m)
        for a in inds:B[j*d:(j+1)*d,2*a:2*a+2]=K[h]@C[a]%p;Z[n+a,h]=1
        assert rank(B[j*d:(j+1)*d],p)==d
    assert rank(B,p)==k*d and t-k*m>=2
    # Each matched kernel line has independently scaled genuine block evaluations.
    D=rng.integers(1,p,(t,t));np.fill_diagonal(D,0)
    P=(D[:,:,None]*H%p).reshape(t,2*t)
    assert rank(np.vstack((B,P)),p)==k*d+t
    Z[n:,:t]=(Z[n:,:t]+D.T)%p
    # Direct full residual, using no Schur compression, for small formats.
    if lit:
        E=np.zeros((n*d,t*(u+v)),np.int64)
        for h in range(n):
            for a in range(t):E[h*d:(h+1)*d,a*(u+v):(a+1)*(u+v)]=Z[n+a,h]*(K[h]@T[n+a]%p)%p
        assert rank(E,p)==n*d
        assert original(X,Y,Z,p)==n*u*v
    return nonzero,distinct,bad,int(lit)

def formats():
    for u in range(3,18):
        for v in range(u,28):
            for n in range(v,min(130,(u-1)*(v-1))+1):
                S=u+v-2;r=(n*u*v+n+S-1)//(n+S);q,t=divmod(r,n);d=u*v-r-S
                if q==1 and d>S-2:
                    assert d==S-1 and r==(u-2)*(v-2)+1 and (n-t)*d<=t
                    m=(d+1)//2;assert (u-1)//2*((v-1)//2)>=m and t-(n-t)*m>=2
                    yield n,u,v,t,d

def main():
    cs=list(formats());sel=[z for z in cs if z[0]<=45];larger=[z for z in cs if 45<z[0]<=90];sel+=larger[::max(1,len(larger)//10)];print('arithmetic formats',len(cs),'selected',len(sel),flush=True)
    for p in (10000019,10000079):
        rng=np.random.default_rng(20261206+p);nn=dd=bad=lit=0
        for u,v in ((5,10),(6,7),(6,12),(7,7),(7,10),(8,9),(10,12),(12,14)):
            constrained(u,v,p,rng)
        for n,u,v,t,d in sel:
            a,b,c,l=case(n,u,v,t,d,p,rng,lit=(n,u,v) in ((11,6,7),(13,5,10),(13,7,7)))
            nn+=a;dd+=b;bad+=c;lit+=l
        print('prime',p,'constrained',8,'compressed_full',len(sel),'nonzero_donor',nn,'independent_donor_pairs',dd,'specialization_collisions',bad,'literal_full',lit,flush=True)
if __name__=='__main__':main()
