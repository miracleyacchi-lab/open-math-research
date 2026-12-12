# General exact feasibility inside two-level dense support architecture.
def ceildiv(x,y):return -(-x//y)
def local_dense(a,b,T,r,p):
    if not(a>=3 and b>=1 and 1<=T<=p<=r):return False
    w=a-1;delta=a-2;h=w*b-r;k=p-T
    if not(0<=h<=delta*b):return False
    if h==0:return True
    INF=r+1;dp=[[INF]*(b+1) for _ in range(h+1)];dp[0][0]=0
    for j in range(h+1):
        for x in range(b+1):
            if dp[j][x]>p:continue
            for s in range(1,min(delta,h-j)+1):
                lo=max(1,ceildiv(s*(T+s),k+w*s))
                for e in range(lo,b-x+1):
                    z=dp[j][x]+max(0,T-k*e//s)
                    dp[j+s][x+e]=min(dp[j+s][x+e],z)
    return dp[h][b]<=p
def global_dense(a,b,c,r):
    if not(1<=c<=r and a>=3):return False
    h=(a-1)*b-r;delta=a-2
    if not(0<=h<=delta*b):return False
    opts=[]
    for T in range(1,c+1):
        for p in range(max(T,ceildiv((b+h)*T,b+delta)),min(r,T+r-c)+1):
            if local_dense(a,b,T,r,p):
                opts.append((T,p));break
    F=[0]+[r+1]*c
    for x in range(1,c+1):
        F[x]=min([r+1]+[F[x-T]+p for T,p in opts if T<=x])
    return F[c]<=r
