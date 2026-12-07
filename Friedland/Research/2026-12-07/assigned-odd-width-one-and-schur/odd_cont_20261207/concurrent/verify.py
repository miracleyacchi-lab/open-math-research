"""Exact modular check of multi-triple one-free strip core construction.
Only reduced diagonal-head/core equations, not full original Jacobian.
"""
from fractions import Fraction as F
import numpy as np
import math,sys

def rank(A,p):
 A=np.asarray(A,dtype=np.int64).copy()%p
 r=0
 for j in range(A.shape[1]):
  w=np.flatnonzero(A[r:,j])
  if not len(w):continue
  i=r+w[0]; A[[r,i]]=A[[i,r]]
  A[r]=A[r]*pow(int(A[r,j]),-1,p)%p
  if r+1<len(A):A[r+1:,j:]=(A[r+1:,j:]-A[r+1:,j,None]*A[r,j:])%p
  r+=1
  if r==len(A):break
 return r

def det(A,p):
 A=np.asarray(A,dtype=np.int64).copy()%p;n=len(A);d=1
 for j in range(n):
  w=np.flatnonzero(A[j:,j]);
  if not len(w):return 0
  i=j+w[0]
  if i!=j:A[[j,i]]=A[[i,j]];d=-d
  t=int(A[j,j]);d=d*t%p
  A[j]=A[j]*pow(t,-1,p)%p
  A[j+1:,j:]=(A[j+1:,j:]-A[j+1:,j,None]*A[j,j:])%p
 return d%p

def layout(h,k):
 a=2*h+1;t=4*k-a;w=k-t
 assert t>=1 and w>=(t+1)//2 and k<=h
 I=iter(range(1,h+1));J=iter(range(h+1,a))
 ii=lambda:next(I);jj=lambda:next(J)
 groups=[[0,ii(),jj()]]
 typ=['A']
 for _ in range((t-1)//2):groups.append([ii(),ii(),jj()]);typ.append('I')
 for _ in range((t-1)//2):groups.append([ii(),jj(),jj()]);typ.append('J')
 for _ in range(w):groups.append([ii(),ii(),jj(),jj()]);typ.append('Q')
 assert sorted(sum(groups,[]))==list(range(a))
 spI=iter([G[1] for G in groups[t:]]);spJ=iter([G[3] for G in groups[t:]])
 ys=[];zs=[]; checks=[]
 for G,T in zip(groups,typ):
  if T=='A':
   _,i,j=G;u=next(spI);v=next(spJ);ys.append([u]);zs.append([j,v]);checks.append((i,0,'I',j,v))
  elif T=='I':
   i,j,l=G;v=next(spJ);ys.append([i]);zs.append([l,v]);checks.append((j,i,'I',l,v))
  elif T=='J':
   i,j,l=G;u=next(spI);ys.append([i,u]);zs.append([j]);checks.append((l,j,'J',i,u))
  else:ys.append([G[0]]);zs.append([G[2]])
 assert len(set(sum(ys,[])))==sum(map(len,ys));assert len(set(sum(zs,[])))==sum(map(len,zs))
 return groups,typ,ys,zs,checks

def local(lam,mu,G,Y,Z,h,p):
 I=set(range(1,h+1));J=set(range(h+1,2*h+1));inv=lambda x:pow(int(x)%p,-1,p)
 C=[];inh=[]
 for j in G:
  P=sum((mu[0]-mu[v]) if j==0 or j in J else (mu[v]-mu[j])*(lam[0]-lam[v])*inv(lam[v]-lam[j]) for v in Z)%p
  Q=sum((lam[0]-lam[u]) if j==0 or j in I else (lam[u]-lam[j])*(mu[0]-mu[u])*inv(mu[u]-mu[j]) for u in Y)%p
  C.append([-lam[j]*P,P,-mu[j]*Q,Q]);
  terms=[]
  if j in I:
   for v in Z:terms.append((j,v,np.array([-lam[v],1,0,0],dtype=np.int64)*inv(lam[v]-lam[j])%p))
  if j in J:
   for u in Y:terms.append((u,j,np.array([0,0,-mu[u],1],dtype=np.int64)*inv(mu[u]-mu[j])%p))
  inh.append(terms)
 return np.array(C,dtype=np.int64).T%p,inh

def random_basis(n,supports,p,rng):
 while True:
  B=rng.integers(0,p,(n,n),dtype=np.int64)
  for l,S in enumerate(supports):
   B[:,S[0]]=(-sum((B[:,j] for j in S[1:]),np.zeros(n,dtype=np.int64)))%p
   B[l,S[0]]=(B[l,S[0]]+1)%p
  if rank(B,p)==n:return B

def prepare(h,k,p,rng):
 a=2*h+1;G,T,Y,Z,CHECK=layout(h,k);t=4*k-a
 for tries in range(1,1001):
  lam=rng.choice(p,a,replace=False).tolist();mu=rng.choice(p,a,replace=False).tolist()
  rows=[];ok=True
  for l,g in enumerate(G):
   C,terms=local(lam,mu,g,Y[l],Z[l],h,p)
   if len(g)==4:
    if not det(C,p):ok=False;break
    continue
   # left null cofactor row; annihilates free scalar columns
   v=np.array([(-1)**i*det(np.delete(C,i,axis=0),p) for i in range(4)],dtype=np.int64)%p
   assert np.all(v@C%p==0)
   j,ref,side,x1,x2=CHECK[l]
   jterms=terms[g.index(j)]
   vals={ (u,w):int(v@wgt%p) for u,w,wgt in jterms }
   corner=(vals[(j,x1)]-vals[(j,x2)]) if side=='I' else (vals[(x1,j)]-vals[(x2,j)])
   if corner%p==0:ok=False;break
   rows.append([(j,u,w,int(v@wgt%p)) for j,ts in zip(g,terms) for u,w,wgt in ts])
  if ok:
   assert len(rows)==t
   return G,Y,Z,rows,tries
 raise RuntimeError('no slopes')

def trial(h,k,p,limit=None):
 a=2*h+1;t=4*k-a;D=a*h*h-k*(2*a-3);q=(D+t-1)//t
 rng=np.random.default_rng(20261207+h*100+k*10+p)
 G,Y,Z,terms,tries=prepare(h,k,p,rng)
 mask=np.ones((a,h,h),dtype=bool)
 for l in range(k):mask[:,l,l]=False;mask[l,:,l]=False;mask[l,l,:]=False
 assert int(mask.sum())==D
 Y=[[j-1 for j in s] for s in Y];Z=[[j-h-1 for j in s] for s in Z]
 rows=[]
 for _ in range(q if limit is None else min(q,limit)):
  X=random_basis(a,G,p,rng);U=random_basis(h,Y,p,rng);V=random_basis(h,Z,p,rng)
  for terms_l in terms:
   F0=np.zeros((a,h,h),dtype=np.int64)
   for j,u,v,co in terms_l:
    F0+=co*X[:,j,None,None]*U[None,:,u-1,None]*V[None,None,:,v-h-1]
   rows.append((F0%p)[mask])
 A=np.array(rows);R=rank(A,p);exp=min(len(A),D)
 # verify rank against exact expectation for this chosen random specialization; retries not hidden
 print(f'h={h} a={a} k={k} t={t} p={p} D={D} q_bound={q} blocks={len(A)//t} rows={len(A)} rank={R} target={exp} slope_trials={tries}',flush=True)
 assert R==exp
 return R

if __name__=='__main__':
 for p in [1009,1013]:
  trial(3,2,p)
  trial(8,5,p)
  trial(13,8,p,24)
  trial(18,11,p,24)
