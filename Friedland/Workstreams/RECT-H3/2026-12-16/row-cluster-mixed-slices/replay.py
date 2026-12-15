# Combined from executed plan.py and replay.py, p=1009.
# Requires numpy and numba. Seed 2026121603.
import numpy as np
from numba import njit
P=1009
def cd(n,d):return (n+d-1)//d
def mincost(s,w,B,n,c,mixed=False):
 if w==0:return 0
 own=s*B-w;u=cd(w,s);Q=max(0,c-own);v=n-own
 ans=cd(w*max(0,Q-v//u),min(B,w))
 if mixed and w>B and u>1:
  H=min(Q,v//u);h0=max(0,(v-Q)//(u-1))
  for h in {0,H,min(H,h0),min(H,h0+1)}:
   k=min(Q-h,v-u*h);ans=min(ans,k+cd(w*(Q-h-k),B))
 return ans
def local(a,B,c,r,e,plan=False,mixed=False):
 n=a*B-e;N=r-n
 if N<0 or n<0:return None
 opts=[]
 for s in range(1,a+1):
  for w in range(min(e,s*B,B+max(0,s-2))+1):
   if s*B-w>n:continue
   M=mincost(s,w,B,n,c,mixed)
   if M<=N:opts.append((s,w,M))
 inf=N+1;dp=[[inf]*(e+1) for _ in range(a+1)];dp[0][0]=0;prev={}
 for s,w,M in opts:
  for i in range(s,a+1):
   for j in range(w,e+1):
    v=dp[i-s][j-w]+M
    if v<dp[i][j]:dp[i][j]=v;prev[i,j]=(s,w,M)
 if dp[a][e]>N:return None
 if not plan:return dp[a][e]
 i,j=a,e;out=[]
 while i:
  s,w,M=prev[i,j];out.append((s,w,M));i-=s;j-=w
 return out
def gate(a,b,c,plan=False,mixed=False):
 r=cd(a*b*c,a+b+c-2);E=a*b-r
 dp=[1]+[0]*b;opts=[]
 for B in range(1,b+1):
  for e in range(max(0,a*B-r),min(a*B,E)+1):
   if local(a,B,c,r,e,mixed=mixed) is not None:
    opts.append((B,e))
    for x in range(B,b+1):dp[x]|=dp[x-B]<<e
 if not(dp[b]>>E&1):return None
 if not plan:return True
 x,j=b,E;res=[]
 while x:
  B,e=next((B,e) for B,e in opts if B<=x and e<=j and dp[x-B]>>(j-e)&1)
  res.append((B,e,local(a,B,c,r,e,True,mixed)));x-=B;j-=e
 return res
rng=np.random.default_rng(2026121603)
@njit
def elim(A,full,inv):
 A=A.copy();m,n=A.shape;k=0;piv=[]
 for j in range(n):
  i=k
  while i<m and A[i,j]==0:i+=1
  if i==m:continue
  for l in range(j,n):A[k,l],A[i,l]=A[i,l],A[k,l]
  d=inv[A[k,j]]
  for l in range(j,n):A[k,l]=A[k,l]*d%1009
  for h in range(0 if full else k+1,m):
   if h==k:continue
   x=A[h,j]
   if x==0:continue
   for l in range(j,n):A[h,l]=(A[h,l]-x*A[k,l])%1009
  piv.append(j);k+=1
  if k==m:break
 return A,piv
inv=np.array([0]+[pow(i,-1,P) for i in range(1,P)],dtype=np.int64)
def null(A):
 R,p=elim(A,True,inv);n=R.shape[1];f=[i for i in range(n) if i not in p]
 N=np.zeros((n,len(f)),dtype=np.int64)
 for k,i in enumerate(f):
  N[i,k]=1
  for l,j in enumerate(p):N[j,k]=-R[l,i]%P
 return N
def rank(A):return len(elim(A,False,inv)[1])
def vec(n):return rng.integers(0,P,n,dtype=np.int64)
def local_rank(a,B,c,x,z,ids,ys):
 W=null(np.array([np.kron(x[i],ys[i])%P for i in ids],dtype=np.int64).reshape(len(ids),a*B))
 e=W.shape[1];W=W.reshape(a,B,e);rows=[]
 for i in range(len(x)):
  X=np.einsum('a,abe->be',x[i],W)%P
  if i in ys:
   Y=np.einsum('b,abe->ae',ys[i],W)%P
   X=np.vstack((X,Y))
  rows.append(np.kron(X,z[i].reshape(1,c))%P)
 return e,rank(np.concatenate(rows,axis=0))
def check(a,b,c,mixed=False):
 r=cd(a*b*c,a+b+c-2);E=a*b-r;plan=gate(a,b,c,True,mixed);assert plan
 assert sum(B for B,e,rs in plan)==b and sum(e for B,e,rs in plan)==E
 owner=[];st=0
 for B,e,rs in plan:
  n=a*B-e;ids=list(range(st,st+n));st+=n;owner.append(ids)
  assert sum(s for s,w,M in rs)==a and sum(w for s,w,M in rs)==e
  assert sum(M for s,w,M in rs)<=r-n
  for s,w,M in rs:
   assert w<=min(s*B,B+max(0,s-2))
   assert M==mincost(s,w,B,n,c,mixed)
 assert st==r
 for attempt in range(4):
  x=[vec(a) for _ in range(r)];z=[vec(c) for _ in range(r)];vals=[]
  for (B,e,rs),ids in zip(plan,owner):
   ys={i:vec(B) for i in ids};vals.append(local_rank(a,B,c,x,z,ids,ys))
  if all(ee==e and rr==e*c for (_,e,_),(ee,rr) in zip(plan,vals)):break
 assert all(ee==e and rr==e*c for (_,e,_),(ee,rr) in zip(plan,vals))
 print('PASS',a,b,c,'rank',sum(rr for ee,rr in vals),'target',E*c,'plan',plan,'attempt',attempt+1)
 B,e,rs=max(plan,key=lambda p:sum(1 for s,w,M in p[2] if s>1));n=a*B-e
 xx=[vec(a) for _ in range(r)];zz=[vec(c) for _ in range(r)];ys={i:vec(B) for i in range(n)}
 offset=own=0;ext=n
 for s,w,M in rs:
  for i in range(own,own+s*B-w):
   xx[i]=np.zeros(a,dtype=np.int64);xx[i][offset:offset+s]=vec(s)
  own+=s*B-w
  for i in range(ext,ext+M):
   xx[i]=np.zeros(a,dtype=np.int64);xx[i][offset:offset+s]=vec(s)
  ext+=M;offset+=s
 assert own==n and ext<=r
 ee,rr=local_rank(a,B,c,xx,zz,list(range(n)),ys);assert ee==e and rr==e*c
 print('ROW-SPLIT PASS',a,b,c,'B',B,'rank',rr)
if __name__=='__main__':
 for v in [(9,9,29),(9,11,22),(9,9,20),(13,13,54),(13,15,30)]:check(*v)
 for v in [(9,17,32),(10,10,26)]:check(*v,mixed=True)
# Observed on separate original executed scripts:
# a,b,c : shared full quotient rank ; selected row-split rank ; first attempt
# 9,9,29 : 812 ; 348 ; 1
# 9,11,22 : 968 ; 352 ; 1
# 9,9,20 : 720 ; 240 ; 1
# 13,13,54 : 2808 ; 1728 ; 1
# 13,15,30 : 2700 ; 540 ; 1
# 9,17,32 : 2080 ; 608 ; 1
# 10,10,26 : 1040 ; 624 ; 1
# The combined repository copy has not been independently re-run.
