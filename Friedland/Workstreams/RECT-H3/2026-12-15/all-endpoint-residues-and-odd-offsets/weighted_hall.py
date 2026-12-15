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
        if p[dst]<0:return ans
        path=[];j=dst
        while j!=src:
            i=p[j];path.append((i,j));j=i
        d=min(adj[i][j] for i,j in path)
        for i,j in path:adj[i][j]-=d;adj[j][i]+=d
        ans+=d

def check(a,b,c,l,mu,u,v,graph=False):
    n=a-2;L=n+b;r=n*b+l;E=2*b-l;N=b-l
    assert 4<=a<=b<c<(a-1)*(b-1)
    assert 0<=r*L-c*E<L+c
    assert 2*c-r-n*n==mu and L<E<2*(L-1)
    assert len(u)==len(v)==N and sum(u)<=n*l and sum(v)<=(n-1)*N
    for uj,vj in zip(u,v):
        assert 0<=uj<=l and 0<=vj<=N-1
        assert (n+1)*uj+n*vj>=2*c-r-n
    if graph:
        S=l+2*N;T=S+1
        edges=[(S,i,n) for i in range(l)]+[(S,l+i,n-1) for i in range(N)]
        edges += [(i,l+N+j,1) for i in range(l) for j in range(N)]
        # Solve separate networks so target big/normal degrees themselves are checked.
        hardmax=edges+[(l+N+j,T,d) for j,d in enumerate(u)]
        assert maxflow(T+1,S,T,hardmax)==sum(u)
        hardmax=[(S,l+i,n-1) for i in range(N)] + [(l+i,l+N+j,1) for i in range(N) for j in range(N) if i!=j]
        hardmax += [(l+N+j,T,d) for j,d in enumerate(v)]
        assert maxflow(T+1,S,T,hardmax)==sum(v)

for n in list(range(2,402))+[1000,10000]:
    a=n+2; b=a; c=n*n+n+1
    N=b-1; k=(N+1)//2
    check(a,b,c,1,1,[1]*k+[0]*(N-k),[n-2]*k+[n]*(N-k),n<=16)
    b=2*n+2; c=(3*n*n+3*n+2)//2
    check(a,b,c,2,n,[1]*(b-2),[n-1]*(b-2),n<=16)
print('weighted Hall: 804 arithmetic profiles and 60 explicit flows PASS')
