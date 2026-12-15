"""G62-R: explicit cut-shear bin + actual divided differences (exact prime fields)."""
import numpy as np
from math import lcm
from sympy import isprime,primitive_root
from field import rank, inv
from collections import Counter

def samples(M,L,h):
 m=M+h;q,s=divmod(m,L);a,b=divmod(M,L)
 ev=[q+int(j>=L-s) for j in range(L)]
 e=[a+int(j>=L-b) for j in range(L)]
 J=[j for j in range(L) if ev[j]-e[j]==1]
 assert len(J)==h and min(e)>=1 and all(ev[j]-e[j] in [0,1] for j in range(L))
 perm=lambda j:(j+s)%L
 seen=set();cycles=[]
 for base in range(L):
  if base in seen:continue
  cyc=[];j=base
  while j not in seen:
   seen.add(j);cyc.append(j);j=perm(j)
  cycles.append((cyc,sum(e[j] for j in cyc)))
 N=lcm(*(deg for _,deg in cycles));k=max(1,10000//N+1)
 while not isprime(k*N+1):k+=1
 p=k*N+1
 if p>5000000:return None
 gen=int(primitive_root(p));ts=[];zs=[];used=set()
 for cyc,deg in cycles:
  om=pow(gen,(p-1)//deg,p)
  for i in range(1000):
   alpha=pow(gen,i,p)
   roots=[alpha*pow(om,j,p)%p for j in range(deg)]
   if not used.intersection(roots):break
  else:raise Exception("overlapping roots")
  used.update(roots)
  weights={j:1 for j in cyc};weights[cyc[-1]]=pow(-1,len(cyc),p)*pow(pow(alpha,deg,p),-1,p)%p
  for t in roots:
   z=np.zeros(L,dtype=np.int64);z[cyc[0]]=1
   for j in cyc:
    zz=-int(z[j])*pow(weights[j]*pow(t,e[j],p)%p,-1,p)%p
    if perm(j)==cyc[0]:assert zz==1
    else:z[perm(j)]=zz
   ts.append(t);zs.append(z)
 assert len(ts)==M
 extra=np.eye(L,dtype=np.int64)[[perm(j) for j in J]]
 return p,np.array(ts),np.array(zs),extra,J

def bins(M,K,d,L,h,eps,p):
 m=M+h;total=K*L;position=0;db=[];E=np.eye(K,dtype=np.int64)
 for j in range(d):
  if position>=total:break
  end=min(position+m,total)
  cols=list(range(position//L,(end-1)//L+1));B=E[cols].copy()
  if end%L: # outgoing column shared with next bin, or tail
   assert len(cols)>=2
   B[-1]=(B[-1]-eps*B[-2])%p
  db.append(B);position=end
 if position<total:
  end=min(total,position+M)
  ordinary=E[list(range(position//L,(end-1)//L+1))].copy()
  useordinary=True
 else:
  ordinary=E[[0]].copy();useordinary=False
 assert len(ordinary)+sum(map(len,db))<=M
 return db,ordinary,useordinary

def check(M,K,d,L,h):
 res=samples(M,L,h)
 if res is None:return None
 p,t,Z,U,J=res;desired=min(M*(d+1)+d*h,K*L)
 # interpolation values and monic polynomials
 H=[1]
 for x in t:
  H=([0]+H)
  for j in range(len(H)-1):H[j]=(H[j]-int(x)*H[j+1])%p
 Ps=[np.array(H[M-s:]) for s in range(M)]
 Q=np.array([[sum(int(co)*pow(int(x),j,p) for j,co in enumerate(poly))%p for poly in Ps] for x in t],dtype=np.int64);Qinv=inv(Q,p)
 rng=np.random.default_rng(M*100000+K*1000+d*100+L*10+h)
 for trial in range(12):
  eps=int(rng.integers(1,p));eta=int(rng.integers(1,p))
  db,ordinary,useordinary=bins(M,K,d,L,h,eps,p)
  # exact module/evaluation-bin rank
  def br(B):
   vals=np.array([sum((pow(int(x),j,p)*C for j,C in enumerate(B)),start=np.zeros(K,dtype=np.int64))%p for x in t])
   return (vals[:,:,None]*Z[:,None,:]).reshape(M,-1)%p
  BA=[]
  if useordinary:BA.append(br(ordinary))
  for B in db:BA.extend([br(B),(B[-1][None,:,None]*U[:,None,:]).reshape(h,-1)%p])
  brank=rank(np.concatenate(BA),p)
  if brank!=desired:continue
  db=sorted(db,key=len,reverse=True);b=len(db);u=len(db[0]);n0=len(ordinary)
  C=np.zeros((M,K),dtype=np.int64);C[:n0]=ordinary
  for j in range(n0-1,-1,-1):
   for s in range(j):C[s]=(C[s]-Ps[j][s]*C[j])%p
  start=n0;ends=[]
  for j,B in enumerate(db):
   C[start:start+len(B)]=B*pow(eta,b-j,p)%p
   start+=len(B);ends.append(start-1)
  W=Qinv[ends];assert np.all(W.sum(1)%p==0)
  Y=Q@C%p
  vs=[pow(int(x),u,p) for x in t]
  A=[]
  for i in range(M):
   DD=np.array([(vs[j]-vs[i])*pow((int(t[j])-int(t[i]))%p,-1,p)%p if i!=j else 0 for j in range(M)])
   R=np.vstack([Y[i],(W*DD)@Y%p])
   A.append((R[:,:,None]*Z[i][None,None,:]).reshape(b+1,-1)%p)
  extra=(W@Y%p)[:,None,:,None]*U[None,:,None,:]
  rr=rank(np.concatenate(A+[extra.reshape(b*h,-1)]),p)
  if rr==desired:return (rr,desired,brank,p,trial+1,b)
 raise Exception((M,K,d,L,h,p,desired,brank,rr if 'rr' in locals() else None))

if __name__=='__main__':
 rng=np.random.default_rng(6201);items=[]
 for K in range(4,14):
  for d in range(1,K-1):
   for M in [K+d,K+d+1,2*K]:
    for L in range(1,min(M,13)+1):
     for h in range(1,L+1):
      items.append((M,K,d,L,h))
 rng.shuffle(items);counts=Counter();n=0
 for M,K,d,L,h in items:
  r=check(M,K,d,L,h)
  if r is None:continue
  s=(M+h)%L
  tags=['all']
  if h>s:tags+=['wrap']
  if s==0:tags+=['zero residue']
  if any(0<x<s and x>s-h for x in [(-j*(M+h))%L for j in range(d)]):tags+=['old cut failure']
  if d*(M+h)>=K*L:tags+=['derivative-only saturation']
  if M*(d+1)+d*h<K*L:tags+=['underfull']
  counts.update(tags);n+=1
  print(M,K,d,L,h,*r,','.join(tags),flush=True)
  if n>=350:break
 print('PASS',dict(counts),flush=True)
