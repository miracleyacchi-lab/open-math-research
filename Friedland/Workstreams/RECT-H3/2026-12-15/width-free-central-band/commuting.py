"""Exact commuting high-normal chart controls (not whole Jacobian ranks)."""
import numpy as np
from fractions import Fraction as F
P=1009
def rref(M):
 A=np.array(M,dtype=np.int64,copy=True)%P;r=0;piv=[]
 for j in range(A.shape[1]):
  js=np.flatnonzero(A[r:,j])
  if not len(js):continue
  i=r+int(js[0]);A[[r,i]]=A[[i,r]]
  A[r]=A[r]*pow(int(A[r,j]),-1,P)%P
  col=A[:,j].copy();col[r]=0
  A=(A-col[:,None]*A[r])%P
  r+=1;piv.append(j)
  if r==A.shape[0]:break
 return A,piv
def inv(A):
 n=A.shape[0];R,p=rref(np.concatenate([A,np.eye(n,dtype=np.int64)],axis=1))
 if p!=list(range(n)):return None
 return R[:,n:]
def verify(a,b,k,u,e):
 s=k+1;n=s*u-e;g=a-k-3;E=s*b+a-2
 rng=np.random.default_rng(a*b*b+u+e)
 ts=np.arange(1,P,dtype=np.int64);rng.shuffle(ts)
 nodes=[];powers=set()
 for z in ts:
  w=pow(int(z),u,P)
  if w in powers:continue
  nodes.append(int(z));powers.add(w)
  if len(nodes)==b:break
 assert len(nodes)==b and n<=b
 own=np.array([min(j//u,k) for j in range(b)])
 group=np.array([int(j==k) for j in own])
 B0=np.eye(b,dtype=np.int64);B0[-1,:-1]=-1
 Ms=[];Cs=[]
 for l in range(g):
  while 1:
   U=rng.integers(P,size=(b-1,b-1))
   if inv(U) is not None:break
  q=B0[:,:-1]@U%P
  assert np.all((group@q)%P)
  V=np.concatenate([q,B0[:,-1:]],axis=1);V1=inv(V);assert V1 is not None
  theta=rng.choice(P,size=b-1,replace=False)
  phi=rng.integers(P,size=b-1)
  M=(np.concatenate([q*theta,q@rng.integers(P,size=(b-1,1))%P],axis=1)@V1)%P
  N=(np.concatenate([q*phi,q@rng.integers(P,size=(b-1,1))%P],axis=1)@V1)%P
  Ms.append(M);Cs.append(group@N%P)
 def idx(p,j):return s+p*b+j
 def mk(parts):
  row=np.zeros(E*u,dtype=np.int64)
  for j,v in parts:row[j*u:(j+1)*u]+=v
  return row
 AA=[];ta=[[pow(z,(p+1)*u,P) for z in nodes] for p in range(s)]
 # The first k R scalars are constrained to zero by owning all u roots.
 for i in range(n):
  Phi=np.array([pow(nodes[i],p,P) for p in range(u)])
  AA += [mk([(own[i],Phi)])]+[mk([(idx(p,i),Phi)]) for p in range(s)]
  for j in range(b):
   if j!=i:AA.append(mk([(idx(p,j),(ta[p][i]-ta[p][j])*Phi) for p in range(s)]))
  for l in range(g):
   z=[(s+s*b+l,Phi),(k,-Cs[l][i]*Phi)]
   z += [(idx(k,j),-Ms[l][j,i]*Phi) for j in range(b)]
   AA.append(mk(z))
 rank=len(rref(AA)[1]);assert rank==E*u,(a,b,k,u,e,rank,E*u)
 print("commuting kb chart rank",a,b,k,u,e,rank)
for tup in [(8,30,2,6,2),(8,30,2,9,3),(9,30,3,7,3)]:verify(*tup)
cnt=0
for k in range(2,102):
 for t in [3,4,19]:
  s=k+1;a=t*s-1;A=a-2;L=t*k*A;b=L-A;c=t*A*(k*(t-1)-1)
  r=a*A*(k*(t-1)-1);E=a*b-r
  assert a<=b<c<(a-1)*(b-1) and E-L==k*b and r*L==c*E
  p=b//a;T=s*c-r;J=(T+p-1)//p
  assert p>=2*k-1 and J*k<=T
  assert a*p<=b
  cnt+=1
print("perfect square-width family controls",cnt)
cnt=0
for a in range(5,65):
 for k in range(1,(a-3)//2+1):
  s=k+1;A=a-2;al=k*A; b=10*a**4;E=s*b+A;r=a*b-E;L=b+A;c=r*L//E
  T=s*c-r;p=(al+s-1)//s-1;J=(T+p-1)//p
  u=(L*p+al-1)//al
  assert p>=2*k-1 and J*k<=T and J<=2*a
  assert s*u-p<=b and u>p and r*L-c*E>2*a*al
  cnt+=1
print("large-width rounding endpoint controls",cnt)
print("PASS: arithmetic and local chart ranks only")
