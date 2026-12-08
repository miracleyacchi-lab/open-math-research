import numpy as np
from numba import njit
@njit
def rank(M,p):
    M=M.copy()%p
    h,w=M.shape;r=0
    for j in range(w):
        if r==h:break
        k=r
        while k<h and M[k,j]==0:k+=1
        if k==h:continue
        if k!=r:
            tmp=M[r].copy();M[r]=M[k];M[k]=tmp
        z=M[r,j]; d=1;e=p-2
        while e:
            if e%2:d=d*z%p
            z=z*z%p;e//=2
        for i in range(j,w):M[r,i]=M[r,i]*d%p
        for k in range(r+1,h):
            z=M[k,j]
            if z:
                for i in range(j,w):M[k,i]=(M[k,i]-z*M[r,i])%p
        r+=1
    return r

def ceildiv(x,y):return (x+y-1)//y

def arithmetic():
    n=0
    for m in range(9,40):
        for a in range(9,m+1):
            r=ceildiv(a*m*m,a+2*m-2);t=ceildiv(r,2);p=a//2;e=a%2;k=ceildiv(t-e,p)
            assert k<=m and t-k<=(m-k)*(m-k+1)//2
            assert not e or t-1<=m*(m-1)//2
            n+=1
    assert 7*40**2-240*40-224>0 and 14*40-240>0
    print('finite arithmetic remainder',n,'tail polynomial positive at 40',flush=True)

def mats(X,W,U):
    r,a=X.shape;m=W.shape[1];sj,sk=np.triu_indices(m);aj,ak=np.triu_indices(m,1)
    A=np.eye(a,dtype=np.int64);B=np.eye(m,dtype=np.int64);S=[];C=[];K=[]
    for x,w,u in zip(X,W,U):
        S.extend(np.outer(v,w[sj]*w[sk]).ravel() for v in A)
        S.extend(np.outer(x,v[sj]*w[sk]+w[sj]*v[sk]).ravel() for v in B[1:])
        C.extend(np.outer(v,u[aj]*w[ak]-w[aj]*u[ak]).ravel() for v in A)
        C.extend(np.outer(x,u[aj]*v[ak]-v[aj]*u[ak]).ravel() for v in B[1:])
        K.extend(np.outer(x,v[aj]*w[ak]-w[aj]*v[ak]).ravel() for v in B[1:])
    return np.array(S).T,np.array(C).T,np.array(K).T

def controls():
    for a,m in [(9,9),(9,10),(9,13),(11,11),(11,12),(13,13)]:
        r=ceildiv(a*m*m,a+2*m-2);t=r//2;d=a+m-1
        rng=np.random.default_rng(2026120905+a*100+m)
        X=rng.integers(1,997,(r,a));W=rng.integers(1,997,(r,m));U=np.zeros_like(W)
        U[:t]=W[:t]*np.arange(m)
        S,C,K=mats(X,W,U);N=a*m*m
        J=np.block([[S,np.zeros((S.shape[0],K.shape[1]),np.int64)],[C,K]])
        Y=W+2*U;Z=W-2*U
        A=np.eye(a,dtype=np.int64);B=np.eye(m,dtype=np.int64)
        full=np.array([np.einsum('i,j,k->ijk',u,y,z).ravel() for x,y,z in zip(X,Y,Z) for u in A]+[np.einsum('i,j,k->ijk',x,v,z).ravel() for x,y,z in zip(X,Y,Z) for v in B]+[np.einsum('i,j,k->ijk',x,y,v).ravel() for x,y,z in zip(X,Y,Z) for v in B]).T
        for p in [1009,1013]:
            s0=rank(S[:,:t*d],p);s1=rank(S[:,t*d:],p);s=rank(S,p);k=rank(K,p);h=rank(J,p);f=rank(full,p)
            assert s0==t*d and s1==(r-t)*d and s==S.shape[0] and k==K.shape[1]
            print(f'{a}x{m}x{m} r={r} GF{p} half={s0},{s1} first_jet={h}/{N} full={f}/{N}',flush=True)

if __name__=='__main__':
    arithmetic();controls()
