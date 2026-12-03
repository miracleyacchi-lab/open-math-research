"""F046 sufficient criteria reproduced from previous research for comparison only."""
from itertools import permutations

def ceildiv(x,y):return -(-x//y)
def F(a,b,r,mu,nu):
    u=max(a-mu,0);v=max(b-mu,0)
    return max(0,u*v-min(nu,u)*min(nu,v)-(r-mu-nu))
def bound(a,b,c,r):
    m,t=divmod(r,c);L=c-t;K=min(t,L)
    return (L-K)*F(a,b,r,m,m)+(t-K)*F(a,b,r,m+1,m+1)+K*(F(a,b,r,m,m+1)+F(a,b,r,m+1,m)) if t else c*F(a,b,r,m,m)
def best(a,b,c,r):return min(bound(x,y,z,r) for x,y,z in {(a,b,c),(a,c,b),(b,c,a)})
def old_disjoint(a,b,c,r):
    d=a*b-r;s=a+b-2
    if d<s: return False
    w=min(a,b,a*s//d,b*s//d,c)
    if w<2:return False
    dp=[r+1]*(c+1);dp[0]=0
    for k in range(2,c+1):
        dp[k]=min((dp[k-n]+ceildiv(n*d,s) for n in range(2,min(k,w)+1)),default=r+1)
    return dp[c]<=r


def fan1(a,b,c,r):
    if not(c<r<2*c and min(a,b)>=4):return False
    t=r-c;L=c-t;q=(a-1)*(b-1)+1-r;s=a+b-2
    k1=ceildiv(max(0,q),2);k2=ceildiv(max(0,q-s+2),2)
    return (L*k1+t*k2<=t and k1<=t and k2<=t-1 and k1<=((a-1)//2)*((b-1)//2) and k2<=((a-2)//2)*((b-2)//2))
def fanperfect(a,b,c,r):
    m,t=divmod(r,c);L=c-t;s=a+b-2
    if m<1 or not t or L<2 or r*(s+c)!=a*b*c or s%(m*(m+1)):return False
    K=s//(m*(m+1))
    if K<2 or t!=(K-1)*L:return False
    d=a*b-r
    if d!=(m+1)*(s-m):return False
    return ((a-m)//(m+1))*((b-m)//(m+1))>=K-int(m==1)

def route_example(m,T):
    A=(m+1)**2*T;K=(m+1)**2*T*T+m*T;B=m*(m+1)*K-2*m-A;L=m*A-(m+1)
    return A+m+1,B+m+1,K*L,((m+1)*K-1)*L,K,L
