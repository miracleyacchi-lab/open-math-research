"""G53A/B universal row-unit flow, extreme partial forest, split packets."""
from random import Random
from collections import Counter,deque
def standard(A,B,C):
 L=A+B-2;R=(A*B*C+L+C-1)//(L+C);E=A*B-R;m,q=divmod(R,A);k=B-m
 return L,R,E,m,q,k
def typecheck(A,B,C):
 L,R,E,m,q,k=standard(A,B,C);n=A-q;T=R-C
 assert A<B and L<C<(A-1)*(B-1) and E>=L and m>=k-1
 D0=(k-1)*(C-m)-T;D1=(k-2)*(C-m-1)-T;D0=max(0,D0);D1=max(0,D1)
 # At real perfect endpoint C*=RL/E every present demand is nonnegative.
 if q:assert (k-1)*R*L-R*E-(k-2)*(m+1)*E>=0
 else:assert k*R*L-R*E-(k-1)*m*E>=0
 s0=n*m*min(m-1,(n-1)*(k-1))+q*(m+1)*min(m,n*(k-1))
 s1=n*m*min(m-1,q*(k-2))+q*(m+1)*min(m,max(0,(q-1)*(k-2))) if q else 0
 S=n*m*(m-1)+q*(m+1)*m
 assert n*D0<=s0 and q*D1<=s1 and n*D0+q*D1<=S,(A,B,C,D0,D1,s0,s1,S)
 return [m]*n+[m+1]*q,[D0]*n+[D1]*q
class Flow:
 def __init__(self,N):self.G=[[] for _ in range(N)]
 def add(self,a,b,c):
  x=[b,c,len(self.G[b]),c];y=[a,0,len(self.G[a]),0];self.G[a].append(x);self.G[b].append(y);return x
 def run(self,s,t):
  ans=0;G=self.G;N=len(G)
  while True:
   lv=[-1]*N;lv[s]=0;Q=deque([s])
   while Q:
    u=Q.popleft()
    for v,c,_,_ in G[u]:
     if c and lv[v]<0:lv[v]=lv[u]+1;Q.append(v)
   if lv[t]<0:return ans
   ptr=[0]*N
   def dfs(u,b):
    if u==t:return b
    while ptr[u]<len(G[u]):
     e=G[u][ptr[u]];v,c,j,_=e
     if c and lv[v]==lv[u]+1:
      f=dfs(v,min(b,c))
      if f:e[1]-=f;G[v][j][1]+=f;return f
     ptr[u]+=1
    return 0
   while True:
    f=dfs(s,10**100)
    if not f:break
    ans+=f
def extreme(A,B,C):
 M,D=typecheck(A,B,C);K=[B-m for m in M];s=2*A;t=s+1;F=Flow(t+1)
 supply=[m*(m-1) for m in M]
 for h,cap in enumerate(supply):F.add(s,h,cap)
 for g,d in enumerate(D):F.add(A+g,t,d)
 cap=[[M[h]*(K[g]-1) if h!=g else 0 for g in range(A)]+[supply[h]] for h in range(A)]
 ed={(h,g):F.add(h,A+g,cap[h][g]) for h in range(A) for g in range(A) if cap[h][g]}
 assert F.run(s,t)==sum(D)
 X=[[ed[h,g][3]-ed[h,g][1] if (h,g) in ed else 0 for g in range(A)] for h in range(A)]
 for h in range(A):X[h].append(supply[h]-sum(X[h]))
 waste=sum(supply)-sum(D);cycles=0
 # Interior-support cycle cancellation, keeping row/column marginals.
 while True:
  adj=[[] for _ in range(2*A+1)];cycle=None;pa=list(range(2*A+1))
  def root(i):
   while pa[i]!=i:i=pa[i]
   return i
  for h in range(A):
   for g in range(A+1):
    if not 0<X[h][g]<cap[h][g]:continue
    a,b=h,A+g
    if root(a)!=root(b):
     pa[root(a)]=root(b);adj[a].append((b,h,g));adj[b].append((a,h,g));continue
    prev={a:None};Q=deque([a])
    while b not in prev:
     u=Q.popleft()
     for v,i,j in adj[u]:
      if v not in prev:prev[v]=(u,i,j);Q.append(v)
    cyc=[(h,g)];cur=b
    while cur!=a:
     u,i,j=prev[cur];cyc.append((i,j));cur=u
    assert len(cyc)%2==0
    cycle=cyc;break
   if cycle:break
  if not cycle:break
  d=min(cap[h][g]-X[h][g] if i%2==0 else X[h][g] for i,(h,g) in enumerate(cycle))
  assert d>0
  for i,(h,g) in enumerate(cycle):X[h][g]+=d if i%2==0 else -d
  cycles+=1
 assert [sum(x) for x in X]==supply
 assert [sum(X[h][g] for h in range(A)) for g in range(A+1)]==D+[waste]
 assert all(0<=X[h][g]<=cap[h][g] for h in range(A) for g in range(A+1))
 e=sum(0<X[h][g]<cap[h][g] for h in range(A) for g in range(A+1))
 packets=sum(sum(x%M[h] for x in X[h])//M[h] for h in range(A))
 assert e<=2*A-(not waste) and packets<=A-(not waste)
 return X,e,packets,cycles,waste
def obstacle(n,p,t):
 assert n>=2 and p>=max(n,3) and t>=max(2*n+1,n*n+1)
 A=p*n;B=p*t+1;L=A+B-2;m=(p-1)*t-n+1;C=p*m+1;R=n*C;E=A*B-R
 assert L<C<(A-1)*(B-1) and A<B and E==n*L and R*L==E*C and R%A==n and R%B
 M,D=typecheck(A,B,C);D1=D[-1]
 assert D1==m*(m-p+1)-(n-1) and D1%m==m-n+1 and (m+1)*(D1%m)>D1
 assert min(B-x for x in M)>=2*n-1
 return A,B,C,R,m,D1
if __name__=='__main__':
 rng=Random(53191);co=Counter()
 for i in range(100000):
  A=rng.randrange(3,1000);B=rng.randrange(A+1,2000);L=A+B-2
  if L+1>=(A-1)*(B-1):continue
  C=rng.randrange(L+1,(A-1)*(B-1));typecheck(A,B,C);co['type']+=1
 print('type',co,flush=True)
 for i in range(400):
  A=rng.randrange(4,30);B=rng.randrange(A+1,55);C=rng.randrange(A+B-1,(A-1)*(B-1))
  X,e,p,cy,w=extreme(A,B,C);co['flow']+=1;co['cycles']+=cy;co['max partial']=max(co['max partial'],e);co['max split packets']=max(co['max split packets'],p)
 for n in range(2,32):
  for p in range(max(n,3),max(n,3)+20):
   for t in (max(2*n+1,n*n+1),max(2*n+1,n*n+1)+1,10**6+n):
    obstacle(n,p,t);co['obstacle']+=1
 print('PASS',co,flush=True)
