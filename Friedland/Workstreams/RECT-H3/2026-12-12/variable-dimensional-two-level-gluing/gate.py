# Compact gate: local3 callback may return True only for a proved partial gate.
# Without callback, line/plane/dense exact support formulas and no H2 dependency.
from functools import lru_cache
INF=10**30
def defect(d,b,T,n,m,v):
    if d==1:return max(0,max(0,b-n)*max(0,T-m)-v)
    if n>=2*b:return 0
    if n>=b:
        E=2*b-n;return max(0,E*max(0,T-m)-v*min(2,E))
    U=b-n
    if m>=T:
        nu=max(0,2*T-m);return max(0,U*nu-v*min(2,nu))
    F=T-m;W=U*F;J=n*F+U*m;M=max(F if n else 0,U if m else 0,F+U if m else 0)
    return max(0,2*W+J-2*v,W+M-v)
def cost(d,b,T,p,m,local3=None):
    if d<=2:
        lo,hi=m,max(d*b,m)
        while lo<hi:
            n=(lo+hi)//2
            if defect(d,b,T,n,m,p-m)==0:hi=n
            else:lo=n+1
        return lo
    if m>=d*b:return m
    E=min(d+b-2,d*b-m)
    if m<T:E=min(E,d*(p-m)//(T-m))
    n=d*b-E
    if d==3 and local3:
        for q in range(max(m,3*b-m*(b+1)//T),n):
            if local3(b,T,q,m):return q
    return n
def gate(a,b,c,r,local3=None,planes_only=False):
    L=a+b-2;v=a*b-r;sigma=r*L-v*c
    if sigma<0 or v<L:return False
    @lru_cache(None)
    def inner(a,b,T,p):
        F=[[INF]*(p+1) for _ in range(a+1)];F[0][0]=0
        for h in range(1,a+1):
            for d in range(1,min(h,2)+1 if planes_only else h+1):
                C=[cost(d,b,T,p,m,local3) for m in range(p+1)]
                for m in range(p+1):
                    F[h][m]=min(F[h][m],min(F[h-d][m-j]+C[j] for j in range(m+1)))
        return F[a][p]
    P=[INF]*(c+1)
    for T in range(1,c+1):
        for p in range((v*T+L-1)//L,min(r,(v*T+sigma)//L)+1):
            if min(inner(a,b,T,p),inner(b,a,T,p))<=r:
                P[T]=p;break
    G=[0]+[INF]*c
    for x in range(1,c+1):G[x]=min(G[x-T]+P[T] for T in range(1,x+1))
    return G[c]<=r
