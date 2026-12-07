"""Balanced paired-block arbitrary-quota certificates. Exact integer arithmetic."""
from math import gcd,lcm

def cd(x,y):return -(-x//y)
def parameters(d,m):
 s=d+1;r=cd(s*m*m,m+d);W,k=divmod(r,s);h=m-W;e=d-h
 return s,r,h,k,W,e,h*h-k-e*W

def layout(W,B):
 q,rem=divmod(W,2*B)
 if rem==1:q-=1;rem+=2*B
 return q,rem

def setup(d,m,B):
 s,r,h,k,W,e,A=parameters(d,m);q,rem=layout(W,B)
 L=min(k,(d-2*e)//2)
 if not (1<=h<=d and 1<=k<=h and q>=1 and L>=1):return None
 U=h*h-k-e*rem
 return s,r,h,k,W,e,A,q,L,rem,U

def core_rank(h,U,z):
 C=z*(2*h-z-1);D=z*(z-1);V=min(U,C)
 return min(2*V,V+D)

def costs(p,B,Z):
 s,r,h,k,W,e,A,q,L,rem,U=p
 return [max(0,2*A-core_rank(h,U,z)) for z in Z]

def residual(p,B,T,Z):
 return sum(max(0,x-4*B*t) for x,t in zip(costs(p,B,Z),T))

def full_plan(p,B):
 s,r,h,k,W,e,A,q,L,rem,U=p
 if A<=0:return [0]*s,[0]*s
 t0=cd(A,2*B)
 if t0>q*L:return None
 if s*t0<=q*k:return [t0]*s,[0]*s
 c=[cd(max(0,2*A-core_rank(h,U,z)),4*B) for z in range(k+1)]
 # exact optimal core-count partition for zero bound in this menu
 sv=[t0-x for x in c];dp=[0]*(k+1);prev=[0]*(k+1)
 for z in range(1,k+1):
  dp[z],prev[z]=max((dp[z-j]+sv[j],j) for j in range(1,z+1))
 if s*t0-dp[k]>q*k:return None
 T=[];Z=[];z=k
 while z:
  j=prev[z];T.append(c[j]);Z.append(j);z-=j
 T+=[t0]*(s-len(T));Z+=[0]*(s-len(Z))
 assert residual(p,B,T,Z)==0 and sum(T)<=q*k and max(T)<=q*L
 return T,Z

def fixed_counts(p,B,Z):
 s,r,h,k,W,e,A,q,L,rem,U=p
 D=costs(p,B,Z);cap=q*L;budget=q*k;gain=4*B
 T=[min(cap,x//gain) for x in D]
 if sum(T)>budget:
  rem=budget
  for i,t in enumerate(T):T[i]=min(t,rem);rem-=T[i]
 else:
  rem=budget-sum(T)
  extra=sorted(((D[i]-gain*t,i) for i,t in enumerate(T) if t<cap and D[i]>gain*t),reverse=True)
  for val,i in extra[:rem]:T[i]+=1
 assert sum(T)<=budget and max(T)<=cap
 return residual(p,B,T,Z),T,Z

def bound(d,m,B):
 p=setup(d,m,B)
 if p is None:return None
 s,r,h,k,W,e,A,q,L,rem,U=p
 if A<=0:return 0,[0]*s,[0]*s
 # first test one owner per label (frequently exact); exact DP only when useful
 z=[1]*k+[0]*(s-k);best=fixed_counts(p,B,z)
 if best[0]==0:return best
 if best[0]>=divisor(d,m):
  f=full_plan(p,B)
  if f is not None:return 0,*f
 # uniform core-owner bundles, and no retained core rows
 for z in range(2,k+1):
  n,b=divmod(k,z);Z=[z]*n+([b] if b else [])+[0]*(s-n-(b>0))
  cand=fixed_counts(p,B,Z)
  if cand[0]<best[0]:best=cand
  if best[0]==0:break
 return best

def divisor(d,m):
 s,r,*_=parameters(d,m);return lcm(gcd(r,2*s),gcd(r,m))

def intervals(counts,k):
 # contiguous owner intervals in increasing index; leftover appended then discarded
 s=len(counts);assert sum(counts)<=k
 out=[];l=0
 for z in counts:out.append(list(range(l,l+z)));l+=z
 return out

def schedule(d,m,B,T,Z):
 p=setup(d,m,B);assert p is not None
 s,r,h,k,W,e,A,q,L,rem,U=p
 assert len(T)==len(Z)==s and sum(T)<=q*k and max(T)<=q*L and sum(Z)<=k
 counts=[[0]*s for _ in range(q)];pos=0
 for i,t in enumerate(T):
  for j in range(t):counts[(pos+j)%q][i]+=1
  pos+=t
 assert max(map(sum,counts))<=k and max(max(row) for row in counts)<=L
 assert all(sum(row[i] for row in counts)==t for i,t in enumerate(T))
 blocks=[]
 for row in counts:
  owned=intervals(row,k)
  # ALL pairs active, including zero-owner pairs, for compatibility balancing
  for j in (0,1):blocks.append((B,{i:(j,owned[i]) for i in range(s)}))
 if rem:assert rem>=2;blocks.append((rem,{}))
 core=intervals(Z,k)
 assert sum(B for B,_ in blocks)==W
 return h,k,[(i,i) for i in range(k)],blocks,core

def intercepts(counts,k):
 """Integer affine lower envelope with slopes -2*i, intervals in pair order."""
 s=len(counts);assert sum(counts)<=k
 active=[i for i,z in enumerate(counts) if z]
 if not active:return [0]*s
 b=[None]*s;b[active[0]]=0;boundary=0
 for i,j in zip(active,active[1:]):
  boundary+=counts[i];b[j]=b[i]+(j-i)*(2*boundary-1)
 high=max(x for x in b if x is not None)+2*s*(k+1)+1
 return [high if x is None else x for x in b]

def priorities(k,blocks,core):
 s=len(core);bc=intercepts([len(x) for x in core],k);C=2*s*(k+1)+1
 P=[[C+bc[i]-2*i*l for l in range(k)] for i in range(s)]
 assert min(map(min,P))>=0
 Q=[]
 for B,S in blocks:
  if not S:Q.append([0]*s);continue
  b=intercepts([len(S[i][1]) if i in S else 0 for i in range(s)],k)
  D=C+max(b)+2*s*(k+1)+1
  q=[D+bc[i]-b[i] if i in S else 0 for i in range(s)]
  for i in S:
   assert q[i]>max(P[i])
   for l in S[i][1]:assert all(P[i][l]-q[i]<P[j][l]-q[j] for j in S if j!=i)
  Q.append(q)
 for i,ls in enumerate(core):
  for l in ls:assert all(P[i][l]<P[j][l] for j in range(s) if j!=i)
 return P,Q
