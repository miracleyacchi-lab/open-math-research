"""Exact modular replay of the extra-point/Mobius construction; not proof of general theorem."""
import numpy as np
from math import gcd
from sympy import isprime, primitive_root
def rank(A,p):
 A=A.copy()%p;r=0
 for j in range(A.shape[1]):
  xs=np.flatnonzero(A[r:,j])
  if len(xs)==0:continue
  k=r+xs[0];A[[r,k]]=A[[k,r]]
  A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,p)%p
  A[r+1:,j:]=(A[r+1:,j:]-A[r+1:,j,None]*A[r,j:])%p
  r+=1
  if r==len(A):break
 return r
def inv(A,p):
 n=len(A);A=np.concatenate([A,np.eye(n,dtype=np.int64)],axis=1)%p
 for j in range(n):
  k=j+np.flatnonzero(A[j:,j])[0];A[[j,k]]=A[[k,j]]
  A[j]=A[j]*pow(int(A[j,j]),-1,p)%p
  for i in range(n):
   if i!=j:A[i]=(A[i]-A[i,j]*A[j])%p
 return A[:,n:]
def samples(m,ell):
 # polynomial matrix I+S diag(t^q,...,t^(q+1)); choose split prime
 q,r=divmod(m,ell);g=gcd(r,ell);degree=m//g
 k=10000//m+1
 while not isprime(k*m+1):k+=1
 p=k*m+1;gen=int(primitive_root(p));omega=pow(gen,(p-1)//degree,p)
 perm=lambda j:(j+r)%ell
 seen=set();ts=[];zs=[]
 for base in range(ell):
  if base in seen:continue
  cyc=[];j=base
  while j not in seen:
   seen.add(j);cyc.append(j);j=perm(j)
  alpha=pow(gen,len(ts)//degree,p)
  weights={j:1 for j in cyc};weights[cyc[-1]]=pow(-1,len(cyc),p)*pow(pow(alpha,degree,p),-1,p)%p
  for i in range(degree):
   t=alpha*pow(omega,i,p)%p;z=np.zeros(ell,dtype=np.int64);z[base]=1
   for j in cyc:
    zz=-int(z[j])*pow(weights[j]*pow(t,q+(j>=ell-r),p)%p,-1,p)%p
    if perm(j)==base:assert zz==1
    else:z[perm(j)]=zz
   ts.append(t);zs.append(z)
 assert len(set(ts))==m
 return p,np.array(ts),np.array(zs)
def binrows(cols,ts,zs,K,p):
 A=[]
 for t,z in zip(ts,zs):
  C=np.zeros(K,dtype=np.int64)
  for j,col in enumerate(cols):C[col]=pow(int(t),j,p)
  A.append(np.outer(C,z).ravel()%p)
 return np.array(A)
def check(M,K,d,seed=61):
 c=M*(d+1);l,r=divmod(c,K)
 if not r:return None
 ell=l+1;m=M+1
 p,ts,zs=samples(m,ell)
 bins=[]
 for i in range(d+1):
  a=i*m;b=min(K*ell,(i+1)*m)
  bins.append(list(range(a//ell,(b-1)//ell+1)))
 assert bins[-1] and sum(map(len,bins))<=M
 B=[binrows(x,ts,zs,K,p) for x in bins]
 prefix=np.concatenate(B[:-1]);assert rank(prefix,p)==d*m
 expect=min(c+d,K*ell)
 for star in range(m):
  idx=[i for i in range(m) if i!=star]
  if rank(np.concatenate([prefix,B[-1][idx]]),p)==expect:break
 else:raise Exception("no extra point")
 t=ts[idx];Z=zs[idx];tstar=int(ts[star]);zstar=zs[star]
 # coefficient vectors of monic partial H_M/T^(M-s)
 H=[1]
 for x in t:
  H=([0]+H)
  for j in range(len(H)-1):H[j]=(H[j]-int(x)*H[j+1])%p
 Ps=[np.array(H[M-s:]) for s in range(M)]
 Q=np.array([[sum(int(co)*pow(int(x),j,p) for j,co in enumerate(poly))%p for poly in Ps] for x in t],dtype=np.int64)
 Qinv=inv(Q,p)
 ordinary=bins[-1];db=sorted(bins[:-1],key=len,reverse=True);u=len(db[0]);n0=len(ordinary)
 # express ordinary polynomial in monic basis Ps
 C0=np.zeros((M,K),dtype=np.int64)
 for i,j in enumerate(ordinary):C0[i,j]=1
 for j in range(n0-1,-1,-1):
  for s in range(j):C0[s]=(C0[s]-Ps[j][s]*C0[j])%p
 a=n0;ends=[]
 for x in db:a+=len(x);ends.append(a-1)
 W=Qinv[ends];assert np.all(W.sum(1)%p==0)
 rng=np.random.default_rng(seed+M*K+d)
 for attempt in range(20):
  eta=int(rng.integers(1,p));beta=int(rng.integers(1,p))
  V=lambda x:(pow(int(x),u,p)+beta*int(x))%p
  vs=np.array([V(x) for x in t]);vstar=V(tstar)
  if any(v==vstar for v in vs):continue
  DDstar=np.array([(int(v)-vstar)*pow((int(x)-tstar)%p,-1,p)%p for x,v in zip(t,vs)])
  W2=W*DDstar%p
  assert np.all(W2.sum(1)%p==0)
  C=C0.copy();a=n0
  for j,cols in enumerate(db):
   for col in cols:C[a,col]=pow(eta,d-j,p);a+=1
  Y=Q@C%p
  # use transformed t',v' and genuine completed divided differences.
  t2=[pow((int(x)-tstar)%p,-1,p) for x in t]
  v2=[pow((int(x)-vstar)%p,-1,p) for x in vs]
  A=[]
  for i in range(M):
   DD=np.array([(v2[j]-v2[i])*pow((t2[j]-t2[i])%p,-1,p)%p if i!=j else 0 for j in range(M)])
   R=np.vstack([Y[i],(W2*DD)@Y%p])
   A.append((R[:,:,None]*Z[i][None,None,:]).reshape(d+1,-1)%p)
  extra=((W2@Y%p)[:,:,None]*zstar[None,None,:]).reshape(d,-1)%p
  rr=rank(np.concatenate(A+[extra]),p)
  if rr==expect:return (M,K,d,ell,p,rr,expect,attempt+1)
 raise Exception((M,K,d,ell,p,rr,expect))
if __name__=="__main__":
 n=0
 for K in range(3,13):
  for d in range(1,K-1):
   for M in sorted(set([K+d,K+d+1,2*K])):
    s=check(M,K,d)
    if s:print(*s,flush=True);n+=1
 print("PASS",n,flush=True)
