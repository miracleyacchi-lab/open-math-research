#!/usr/bin/env python3
"""Literal grouped-path check; local detectors use the SAME factor tuple.
Small tests are not the proof of the uniform theorem.
"""
from arithmetic import budget,group_counts,group_stats
import numpy as np
from numba import njit
import sys,time,hashlib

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
    r,L,v,sigma,ks,S=budget(a,m);start=np.cumsum([0]+ks);edges=[]
    for i,D in enumerate(S[:-1]):
        choices=[group_counts(D,g) for g in range(2,min(12,ks[i+1])+1)] if D else [()]
        Gs=next(G for G in choices if group_stats(G)[0]<=ks[i+1]);pos=int(start[i+1]);edge=[]
        for g,n in Gs:
            for _ in range(n):edge.append(list(range(pos,pos+g)));pos+=g
        edges.append(edge)
    dims=[3]+[2]*((a-3)//2);offs=np.cumsum([0]+dims)
    rng=np.random.default_rng(2026120907+a*100003+m)
    Y=rng.integers(1,997,(r,m),dtype=np.int64);Z=rng.integers(1,997,(r,m),dtype=np.int64);X=np.zeros((r,a),np.int64)
    for i,d in enumerate(dims):
        o=offs[i];own=list(range(start[i],start[i+1]));incoming=edges[i-1] if i else []
        groups=incoming+[[j] for j in own if not any(j in G for G in incoming)]
        # Common receiver vector in each group. Different groups have different lines.
        slopes=rng.choice(np.arange(1,997,dtype=np.int64),len(groups),replace=False)
        for t,G in zip(slopes,groups):
            if d==2:x=np.array([1,int(t)])
            else:x=rng.integers(1,997,3,dtype=np.int64)
            X[G,o:o+d]=x
        if i<len(edges):
            for G in edges[i]:
                w=rng.integers(1,997,d,dtype=np.int64)
                for j,l in enumerate(G):X[l,o:o+d]=j*w
    sha=hashlib.sha256(b''.join(t.astype('<i8').tobytes() for t in (X,Y,Z))).hexdigest()
    return X,Y,Z,ks,edges,start,offs,sigma,sha

def rows(d,m,X,Y,Z,own,groups,p):
    N=d*m*m;rs=[]
    for y,z in zip(Y,Z):
        yz=np.outer(y,z).ravel()%p
        for i in range(d):
            w=np.zeros(N,np.int64);w[i*m*m:(i+1)*m*m]=yz;rs.append(w)
    for j in own:
        x,y,z=X[j]%p,Y[j]%p,Z[j]%p
        for h in range(m):
            w=np.zeros((d,m,m),np.int64);w[:,h,:]=np.outer(x,z)%p;rs.append(w.ravel())
            w=np.zeros((d,m,m),np.int64);w[:,:,h]=np.outer(x,y)%p;rs.append(w.ravel())
    for G in groups:
        for i in G:
            for j in G:
                if i!=j:rs.append(np.einsum('i,j,k->ijk',(X[i]-X[j])%p,Y[j]%p,Z[i]%p).ravel()%p)
    return np.asarray(rs,np.int64)

def run(a,m,p,full=False):
    X,Y,Z,ks,edges,start,offs,sigma,sha=factors(a,m);t0=time.monotonic();rs=[]
    for i,k in enumerate(ks):
        d=int(offs[i+1]-offs[i]);M=rows(d,m,X[:,offs[i]:offs[i+1]],Y,Z,range(start[i],start[i+1]),edges[i] if i<len(edges) else [],p)
        rk=rank(M,p);rs.append((rk,d*m*m));
        if rk!=d*m*m:print('LOCAL_SHORTFALL',a,m,p,i,rk,d*m*m,flush=True)
    print('GROUPED',a,m,p,'r',len(X),'slack',sigma,'local',rs,'groups',[list(map(len,g)) for g in edges],'sha',sha,'seconds',round(time.monotonic()-t0,2),flush=True)
    if full:
        M=rows(a,m,X,Y,Z,range(len(X)),[],p);rk=rank(M,p);print('LITERAL_GLOBAL',a,m,p,M.shape,rk,'sha',sha,flush=True)

if __name__=='__main__':
    cases=[tuple(map(int,s.split(','))) for s in sys.argv[1:] if s!='--full'] or [(15,15),(15,26),(17,18),(19,21),(23,24)]
    for a,m in cases:
        for p in (1009,1013):run(a,m,p,'--full' in sys.argv)
