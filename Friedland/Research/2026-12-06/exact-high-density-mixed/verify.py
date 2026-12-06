import numpy as np, networkx as nx
from itertools import product
from math import gcd,lcm

def ceil(a,b):return (a+b-1)//b

def route(s,L,u,v):
 S=u+v-2;D=ceil(L*S,s);J=ceil(L,s)
 H=D-(u-L)*J;a,b=divmod(H,L);h=[a+1]*b+[a]*(L-b)+[J]*(u-L)
 assert min(h[:L]) >= (2*L-2)//s and max(h[:L])<=ceil(L+v-2,s)
 assert all(1<=x<=v-2 for x in h)
 r=[v-1-x for x in h[:L]]
 d=[(s-1)*x-(L-1) for x in h[:L]]+[s*J-L]*(u-L)
 assert min(r+d)>=0 and sum(d)-sum(r)==s*D-L*S
 G=nx.DiGraph();G.add_node('src');G.add_node('sink')
 for i in range(L):
  G.add_edge('src',('i',i),capacity=r[i])
  for j in range(u):
   if i!=j:G.add_edge(('i',i),('j',j),capacity=h[j]-1)
 for j in range(u):G.add_edge(('j',j),'sink',capacity=d[j])
 val,f=nx.maximum_flow(G,'src','sink');assert val==sum(r),(s,L,u,v,h,val,sum(r))
 return D,h,r,d,f

def rank(A,p):
 A=np.array(A,dtype=np.int64).copy()%p;n,m=A.shape;k=0
 for j in range(m):
  if k==n:break
  ix=np.flatnonzero(A[k:,j]);
  if len(ix)==0:continue
  i=k+ix[0];A[[i,k]]=A[[k,i]];A[k,j:]=A[k,j:]*pow(int(A[k,j]),-1,p)%p
  if k+1<n:A[k+1:,j:]=(A[k+1:,j:]-A[k+1:,j,None]*A[k,j:])%p
  k+=1
 return k

def matrix(s,L,u,v,p,seed,remove=0):
 D,h,r,d,f=route(s,L,u,v);rng=np.random.default_rng(seed);I=np.eye(u,dtype=np.int64);J=np.eye(v,dtype=np.int64);Z=np.eye(s,dtype=np.int64)
 def t(x,y,z):return np.einsum('i,j,k->ijk',x,y,z).ravel()%p
 cols=[]
 for i in range(L):
  z=np.array([pow(i+1,k,p) for k in range(s)])
  cols.extend(t(x,J[i],z) for x in I);cols.extend(t(I[i],y,z) for y in J);cols.extend(t(I[i],J[i],w) for w in Z)
 pure=[]
 for i in range(u):
  dest=[]
  if i<L:
   for j in range(u):dest += [j]*f[('i',i)].get(('j',j),0)
   assert len(dest)==r[i]
  else:dest=[None]*(v-h[i])
  for j in dest:
   x=I[i].copy();y=rng.integers(0,p,v)
   if i<L:y[i]=0
   if j is not None:x[j]=1
   pure.append([t(x,y,z) for z in Z])
 assert len(pure)==u*v-D-L
 for arm in pure[:len(pure)-remove]:cols.extend(arm)
 rr=rank(np.array(cols),p);return rr,s*u*v-max(0,s*(D+remove)-L*(u+v-2))

if __name__=='__main__':
 cases=[(3,6,6,7),(3,7,8,9),(3,8,8,10),(4,8,8,9),(4,9,10,11),(5,10,11,12)]
 for p in [1009,1013]:
  for s,L,u,v in cases:
   for remove in [0,2]:
    for seed in range(5):
     got,want=matrix(s,L,u,v,p,seed,remove)
     if got==want:break
    assert got==want,(s,L,u,v,p,remove,got,want)
    print('literal',p,s,L,u,v,remove,got,want,'seed',seed,flush=True)
 rng=np.random.default_rng(104)
 for _ in range(200):
  s=int(rng.integers(3,12));L=int(rng.integers(2*s,4*s+1));u=L+int(rng.integers(0,10));v=u+int(rng.integers(0,14));route(s,L,u,v)
 print('200 flow checks passed')
