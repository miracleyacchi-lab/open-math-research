from collections import Counter
import numpy as np
from previous import rank,poly,peval,cluster_matrix,offsets,basis
from previous_global import null,normals
from math import prod

# Rows 0,1: two endpoints; row 2: shared spare; row 3: carry.
def marks(l,m):return [(i%2,i) for i in range(2*l)]+[(3,i) for i in range(2*l,2*l+m)]
def rootsets(U,V,ms,p):
 out=[];b=len(V);a=len(U)
 for x,y in ms:
  same={j for i,j in ms if i==x}
  coords=[(x,j) for j in range(b) if j not in same]+[(i,y) for i in range(a) if i!=x]+[(2,j) for j in sorted(same-{y})]
  assert len(coords)==len(set(coords))==a+b-2 and not set(coords)&set(ms)
  out.append([U[i]*V[j]%p for i,j in coords])
 return out

def construct(a,b,v,m,l,priv,orient,p,eps):
 assert 2<=v<=a-2 and 2*l+m<=b
 B=a-3;D=B-(v-2);M=3*a+5
 U=[pow(2,-M,p),pow(2,-3*M,p),1,pow(2,-5*M,p)]+[pow(2,i,p) for i in range(1,B)]
 assert len(U)==a
 low={j for s,bs in enumerate(priv) for j in bs[:orient[s][1]]};shared=set(range(l))-set(sum(priv,[]));V=[];lo=0;hi=0
 for j in range(l):
  if j in shared:A=pow(2,100*(a+1)*j,p)
  elif j in low:lo+=1;A=pow(eps,lo,p)
  else:hi+=1;A=pow(eps,-hi,p)
  V.extend([A,A*pow(2,D,p)%p])
 for flag,_ in orient:
  if flag:lo+=1;V.append(pow(eps,lo,p))
  else:hi+=1;V.append(pow(eps,-hi,p))
 while len(V)<b:hi+=1;V.append(pow(eps,-hi,p))
 roots=rootsets(U,V,marks(l,m),p)
 Fs=[[V[2*j]*pow(2,t,p)%p for t in list(range(D,B))+[-3*M,D-M]] for j in range(l)]
 if len(set(sum(Fs,[])))!=l*v:return None
 for j in range(l):
  if Counter(roots[2*j])&Counter(roots[2*j+1])!=Counter(Fs[j]):return None
  if any(set(Fs[j])&set(roots[2*l+i]) for i in range(m)):return None
 return roots,Fs

def params(d,v,m,l):
 n,w=divmod(d,v);priv=[list(range(i*n,(i+1)*n)) for i in range(m)] if m>1 else [list(range(l))]
 return n,w,priv,list(range(sum(map(len,priv)),l))

def verify(a,b,v,m,p,seed):
 d=a+b-2-v;K=a+b-2+d;n,w=divmod(d,v);l=m*n+(m*w+v-1)//v
 n,w,priv,shared=params(d,v,m,l);orient=offsets(a,v,n,w)[:m] if m>1 else [(0,0)];assert len(orient)==m
 rng=np.random.default_rng(seed);want=m*d
 for trial in range(1,51):
  obj=construct(a,b,v,m,l,priv,orient,p,int(rng.integers(2,p)))
  if obj is None:continue
  roots,Fs=obj;polys=[poly(R,p) for R in roots];E=np.zeros((l*v,m*d),dtype=np.int64)
  for i in range(m):
   for j in priv[i]+shared:
    for t,x in enumerate(Fs[j]):E[j*v+t,i*d:(i+1)*d]=[peval(polys[2*l+i],x,p)*pow(x,q,p)%p for q in range(d)]
  if rank(E,p)!=want:continue
  if (2*l+m)*d<=500:assert rank(cluster_matrix(polys,d,K,l,m,priv,p),p)==(2*l+m)*d
  print('ROOT_MODEL',p,a,b,v,m,l,'rank',want,'trial',trial,flush=True);return
 raise AssertionError((a,b,v,m,p))

def actual(a,b,v,m,p,seed):
 d=a+b-2-v;K=a+b-2+d;r=a*b-K;n,w=divmod(d,v);l=m*n+(m*w+v-1)//v;ms=marks(l,m);s=len(ms);assert s<=min(b,r)
 n,w,priv,shared=params(d,v,m,l);rng=np.random.default_rng(seed);I=np.eye(a,dtype=np.int64);J=np.eye(b,dtype=np.int64);want=s*d
 for trial in range(1,31):
  U=list(map(int,rng.integers(1,p,a)));V=list(map(int,rng.integers(1,p,b)));nodes=[x*y%p for x in U for y in V]
  if len(set(nodes))!=a*b:continue
  polys=[poly(R,p) for R in rootsets(U,V,ms,p)]
  if rank(cluster_matrix(polys,d,K,l,m,priv,p),p)!=want:continue
  rest=[(np.array([pow(x,t,p) for x in U],dtype=np.int64),np.array([pow(y,t,p) for y in V],dtype=np.int64)) for t in range(r-s)]
  # At zero verify the polynomial chart against the saturated constraint system.
  W0=np.stack([np.kron(I[x],J[y]) for x,y in ms]+[np.kron(x,y) for x,y in rest])%p
  active=[i for i in range(a*b) if divmod(i,b) not in ms];Lag=np.zeros((a*b,K),dtype=np.int64)
  for i in active:
   x=nodes[i];den=prod((x-nodes[j])%p for j in active if j!=i)%p;Lag[i]=[pow(den,-1,p)*pow(x,t,p)%p for t in range(K)]
  assert rank(W0,p)==r and rank(Lag,p)==K and not np.any(W0@Lag%p)
  for j,(x,y) in enumerate(ms):
   same={z for i,z in ms if i==x};coords=[(x,z) for z in range(b) if z not in same]+[(i,y) for i in range(a) if i!=x]+[(2,z) for z in same-{y}]
   N=null(np.concatenate([W0,np.eye(a*b,dtype=np.int64)[[i*b+z for i,z in coords]]]),p).T
   pred=(Lag@basis(polys[j],d,K,p).T%p).T;assert N.shape[0]==d and rank(np.concatenate([N,pred]),p)==d
  for eps in (1,7,31):
   pts=[((I[x]+eps*(j+1)*I[2])%p,J[y]) for j,(x,y) in enumerate(ms)]+rest
   Q,Ns,W=normals(pts,p,range(s))
   if any(N.shape!=(d,K) for N in Ns):continue
   E=[]
   for j in range(l):
    for i in (2*j,2*j+1):
     Z=np.zeros((d,l*K),dtype=np.int64);Z[:,j*K:(j+1)*K]=Ns[i];E.append(Z)
   for i in range(m):
    Z=np.zeros((d,l*K),dtype=np.int64)
    for j in priv[i]+shared:Z[:,j*K:(j+1)*K]=Ns[2*l+i]
    E.append(Z)
   if rank(np.concatenate(E),p)==want:
    print('ACTUAL_PERTURBED',p,a,b,v,m,l,'rank',want,'trial',trial,'eps',eps,flush=True);return
 raise AssertionError((a,b,v,m,p))

if __name__=='__main__':
 cases=[(6,7,3,1),(5,8,3,1),(6,11,4,1),(8,16,5,2),(10,29,7,3),(12,46,9,4),(15,37,12,5),(18,56,14,6),(21,51,17,7),(25,59,20,8),(10,17,8,2)]
 for a,b,v,m in cases:
  d=a+b-2-v;n,w=divmod(d,v);l=m*n+(m*w+v-1)//v
  if 2*l+m>b or (m>1 and len(offsets(a,v,n,w))<m):print('SKIP inadmissible',a,b,v,m);continue
  for p in (1000003,1000033):verify(a,b,v,m,p,20261204+a*10000+b*100+v+m+p)
 for a,b,v,m in [(6,7,3,1),(5,8,3,1),(6,11,4,1),(8,16,5,2),(10,17,8,2)]:
  d=a+b-2-v;n,w=divmod(d,v);l=m*n+(m*w+v-1)//v
  if 2*l+m>b:continue
  for p in (1000003,1000033):actual(a,b,v,m,p,20261204+a*10000+b*100+v+m+p)
