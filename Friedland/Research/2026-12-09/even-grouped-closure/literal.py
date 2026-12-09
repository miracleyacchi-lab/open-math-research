"""Exact finite certificates for the two remaining even near-square profiles.
All local tests for a format use one common tuple of actual factors.
"""
import hashlib,sys,time
import numpy as np
from numba import njit
from verify import R,menus

@njit(cache=True)
def rank(A,p):
    A=A.copy()%p;n,m=A.shape;k=0
    inv=np.zeros(p,np.int64);inv[1]=1
    for i in range(2,p):inv[i]=p-(p//i)*inv[p%i]%p
    for c in range(m):
        j=k
        while j<n and A[j,c]==0:j+=1
        if j==n:continue
        for l in range(c,m):A[k,l],A[j,l]=A[j,l],A[k,l]
        t=inv[A[k,c]]
        for l in range(c,m):A[k,l]=A[k,l]*t%p
        for j in range(k+1,n):
            t=A[j,c]
            if t==0:continue
            for l in range(c,m):A[j,l]=(A[j,l]+(p-t)*A[k,l])%p
        k+=1
        if k==n or k==m:break
    return k

def factors(a,m):
    r=R(a,m);L=2*m-2;v=m*m-r
    ns=[b*v//L for b in range(2,a,2)]+[r]
    ks=[ns[0]]+[ns[i]-ns[i-1] for i in range(1,len(ns))]
    ss=[b*v-N*L for b,N in zip(range(2,a,2),ns)]+[0]
    start=np.cumsum([0]+ks);edges=[]
    for i,S in enumerate(ss[:-1]):
        gs=next(menus(S,G) for G in range(2,8) if sum(menus(S,G))<=ks[i+1]);pos=int(start[i+1]);edge=[]
        for g in gs:edge.append(list(range(pos,pos+g)));pos+=g
        assert pos<=start[i+2] and sum(g*(g-1) for g in gs)==S
        edges.append(edge)
    rng=np.random.default_rng(2026120911+a*100003+m)
    Y=rng.integers(1,997,(r,m),dtype=np.int64);Z=rng.integers(1,997,(r,m),dtype=np.int64);X=np.zeros((r,a),np.int64)
    for i,k in enumerate(ks):
        o=2*i;own=list(range(start[i],start[i+1]));incoming=edges[i-1] if i else []
        groups=incoming+[[j] for j in own if not any(j in G for G in incoming)]
        slopes=rng.choice(np.arange(1,997,dtype=np.int64),len(groups),replace=False)
        for t,G in zip(slopes,groups):X[G,o:o+2]=[1,int(t)]
        if i<len(edges):
            for G in edges[i]:
                w=rng.integers(1,997,2,dtype=np.int64)
                for j,l in enumerate(G):X[l,o:o+2]=j*w
    sha=hashlib.sha256(b''.join(t.astype('<i8').tobytes() for t in (X,Y,Z))).hexdigest()
    return X,Y,Z,ks,edges,start,sha

def rows(m,X,Y,Z,own,groups,p):
    N=2*m*m;rs=[]
    for y,z in zip(Y,Z):
        yz=np.outer(y,z).ravel()%p
        for i in range(2):
            w=np.zeros(N,np.int64);w[i*m*m:(i+1)*m*m]=yz;rs.append(w)
    for j in own:
        x,y,z=X[j]%p,Y[j]%p,Z[j]%p
        for h in range(m):
            w=np.zeros((2,m,m),np.int64);w[:,h,:]=np.outer(x,z)%p;rs.append(w.ravel())
            w=np.zeros((2,m,m),np.int64);w[:,:,h]=np.outer(x,y)%p;rs.append(w.ravel())
    for G in groups:
        for i in G:
            for j in G:
                if i!=j:rs.append(np.einsum('i,j,k->ijk',(X[i]-X[j])%p,Y[j]%p,Z[i]%p).ravel()%p)
    return np.asarray(rs,np.int64)

def run(a,m,p,lo=0,hi=None):
    X,Y,Z,ks,edges,start,sha=factors(a,m)
    print('FACTORS',a,m,p,'r',len(X),'sha256',sha,flush=True)
    good=True
    for i in range(lo,len(ks) if hi is None else hi):
        M=rows(m,X[:,2*i:2*i+2],Y,Z,range(start[i],start[i+1]),edges[i] if i<len(edges) else [],p)
        t=time.monotonic();rk=rank(M,p);good &= rk==M.shape[1]
        print('BLOCK',a,m,p,i,M.shape,rk,'seconds',round(time.monotonic()-t,2),flush=True)
    print('FORMAT' if lo==0 and hi is None else 'PARTIAL',a,m,p,'PASS' if good else 'FAIL',flush=True)
    return good
if __name__=='__main__':
    a,m,p,*span=map(int,sys.argv[1:]);sys.exit(0 if run(a,m,p,*span) else 1)
