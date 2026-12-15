"""Replay for weighted whole-bus Hall; arithmetic and graph certificates only."""
from collections import deque
def maxflow(n,src,dst,edges):
    adj=[{} for _ in range(n)]
    for i,j,c in edges:
        adj[i][j]=c
        adj[j].setdefault(i,0)
    ans=0
    while True:
        p=[-1]*n
        p[src]=src
        q=deque([src])
        while q and p[dst]<0:
            i=q.popleft()
            for j,c in adj[i].items():
                if c and p[j]<0:p[j]=i;q.append(j)
        if p[dst]<0:return ans,adj
        path=[];j=dst
        while j!=src:
            i=p[j];path.append((i,j));j=i
        d=min(adj[i][j] for i,j in path)
        for i,j in path:adj[i][j]-=d;adj[j][i]+=d
        ans+=d


import numpy as np
P=1009
def make_dirs(n,l,u,v):
    N=len(u); S=l+2*N; T=S+1
    edges=[(S,i,n) for i in range(l)]
    edges += [(i,l+N+j,1) for i in range(l) for j in range(N)]
    edges += [(l+N+j,T,d) for j,d in enumerate(u)]
    flow,adj=maxflow(T+1,S,T,edges)
    assert flow==sum(u)
    dirs=[[l+j for j in range(N) if adj[i][l+N+j]==0] for i in range(l)]
    edges=[(S,l+i,n-1) for i in range(N)]
    edges += [(l+i,l+N+j,1) for i in range(N) for j in range(N) if i!=j]
    edges += [(l+N+j,T,d) for j,d in enumerate(v)]
    flow,adj=maxflow(T+1,S,T,edges)
    assert flow==sum(v)
    dirs += [[l+j for j in range(N) if i!=j and adj[l+i][l+N+j]==0] for i in range(N)]
    return dirs
def rank(A):
    h,w=A.shape
    r=0
    for j in range(w):
        inds=np.flatnonzero(A[r:,j])
        if not len(inds):continue
        i=r+inds[0]
        if i!=r:A[[r,i],j:]=A[[i,r],j:]
        A[r,j:] *= pow(int(A[r,j]),-1,P)
        A[r,j:] %=P
        A[r+1:,j:] -= A[r+1:,j,None]*A[None,r,j:]
        A[r+1:,j:] %=P
        r+=1
        if r==h:break
    return r
def literal(a,b,c,l,u,v):
    n=a-2; r=n*b+l; d=make_dirs(n,l,u,v)
    labels=[(g,d[g][i] if i<len(d[g]) else g) for g in range(b) for i in range(n+(g<l))]
    assert len(labels)==r
    bas=[np.eye(k,dtype=np.int64) for k in (a,b,c)]
    rng=np.random.default_rng(97841)
    def product(x,y,z):return (x[:,None,None]*y[None,:,None]*z[None,None,:]).ravel()%P
    cols=[]
    for g,target in labels:
        y=bas[1][g].copy()
        if target!=g:y[target]=17
        x,z=rng.integers(1,P,a),rng.integers(1,P,c)
        cols += [product(t,y,z) for t in bas[0]]
        cols += [product(x,t,z) for t in bas[1]]
        cols += [product(x,y,t) for t in bas[2]]
    result=rank(np.array(cols).T.copy())
    assert result==a*b*c, (a,b,c,result)
    print((a,b,c), 'literal tangent rank',result,'of',a*b*c)
for n in range(2,5):
    a=n+2; b=a;c=n*n+n+1; N=b-1;k=(N+1)//2
    literal(a,b,c,1,[1]*k+[0]*(N-k),[n-2]*k+[n]*(N-k))
    b=2*n+2;c=(3*n*n+3*n+2)//2
    literal(a,b,c,2,[1]*(b-2),[n-1]*(b-2))
