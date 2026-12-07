#!/usr/bin/env python3
"""Exact finite-field audits of actual common-tail reserved-row/column pole construction.
The mathematical existence argument over C is independent of these tests.
"""
import numpy as np
import sys

def rref(A,p):
 A=np.array(A,dtype=np.int64,copy=True)%p;h,w=A.shape;r=0;ps=[]
 for j in range(w):
  if r==h:break
  q=np.flatnonzero(A[r:,j])
  if not q.size:continue
  k=r+int(q[0]);A[[r,k]]=A[[k,r]];A[r]=A[r]*pow(int(A[r,j]),-1,p)%p
  z=A[:,j].copy();z[r]=0;A=(A-z[:,None]*A[r])%p
  ps.append(j);r+=1
 return A,ps

def rank(A,p):return len(rref(A,p)[1])
def inv(A,p):
 n=len(A);B,ps=rref(np.concatenate([A,np.eye(n,dtype=np.int64)],axis=1),p)
 return B[:,n:] if ps==list(range(n)) else None

def audit(d,K,p,seed):
 s=d+1;ncomp=2*s;Q=d*d-K;H=2*K*(d-1);N=s*d*d;m=(N+K-1)//K-d
 b,R=divmod(Q,2*K);q=m-d-ncomp*b
 assert 0<q<=s and K<=R<2*K and 2*K<=d-2 and b>=s
 assert ncomp*R-2*q*K<=H
 hosts={2*i:((2*((i+1)%s)),2*((i+2)%s)+1) for i in range(q)}
 targets={j for pair in hosts.values() for j in pair};assert len(targets)==2*q
 keep=np.array([i*d+j for i in range(d) for j in range(d) if not(i==j and i<K)])
 rng=np.random.default_rng(seed);E=np.eye(d,dtype=np.int64)[:,:K]
 def rand(shape):return rng.integers(p,size=shape,dtype=np.int64)
 def ev(u,v):return np.outer(u,v).reshape(-1)[keep]%p
 def zero(L):
  ell=L.shape[1];M=np.zeros((ell,d*d),np.int64);M[:,keep]=L.T;M=M.reshape(ell,d,d)
  for _ in range(100):
   u=rand(d);A=np.einsum('eij,i->ej',M,u)%p;B,ps=rref(A,p)
   if len(ps)!=ell:continue
   v=rand(d);v[ps]=0;v[ps]=-(B@v)%p
   if np.any(v):
    assert not np.any(ev(u,v)@L%p)
    return u,v
  raise RuntimeError('zero chart')
 # Random generic flags L' subset L of R or R-K dimensions, with core map injective.
 for trial in range(100):
  lam=rng.integers(3,p,size=(s,K),dtype=np.int64)
  if any(len(set(row))!=K for row in lam):continue
  L=[rand((Q,R)) for _ in range(ncomp)];F=[l[:,:R-K] if j in targets else l for j,l in enumerate(L)]
  if any(rank(l,p)!=R for l in L):continue
  A=np.zeros((H,ncomp*Q),np.int64);r=0;idx={v:i for i,v in enumerate(keep)}
  for l in range(K):
   for side in (0,1):
    for j in range(d):
     if j==l:continue
     v=j*d+l if side==0 else l*d+j
     for i in range(s):
      A[r,2*i*Q+idx[v]]=2-lam[i,l];A[r,(2*i+1)*Q+idx[v]]=lam[i,l]-1
     r+=1
  C=np.concatenate([A[:,i*Q:(i+1)*Q]@f%p for i,f in enumerate(F)],axis=1)
  if rank(C,p)==sum(f.shape[1] for f in F):break
 else:raise AssertionError('core')
 all_retries=0;all_primary=0;all_secondary=0;stored=[]
 for idx in range(ncomp):
  i,c=divmod(idx,2);host=idx in hosts;B=b+host;active=list(range(int(host),B));Aset=set(active)
  js=[j for j in range(s) if j!=i]
  # disjoint matchings in cyclically compressed active set
  shifts=[-z for z in range(1,i if host else i+1)]+[z for z in range(1,d-i if host else d-i+1)]
  assert len(shifts)>=2*K
  selrow=set();selcol=set()
  for a,t in enumerate(active):
   for count,sh in enumerate(shifts[:2*K]):
    h=active[(a+sh)%b];e=(h-t)%B
    j=next(j for j in js if (j-i)%B==e)
    (selrow if count<K else selcol).add((j,t))
  assert len(selrow)==len(selcol)==K*b and not selrow&selcol
  for retry in range(200):
   U=np.zeros((s,B,d),np.int64);V=np.zeros_like(U)
   delta=int(rng.integers(1,p))
   for j in js:
    for t in range(B):
     h=(t+j-i)%B
     if t in Aset and h in Aset:
      u,v=zero(L[idx]);U[j,t]=u*(1 if (j,t) in selrow else delta)%p;V[j,t]=v*(1 if (j,t) in selcol else delta)%p
   # Reserved row/col secondary choices, actual shared tails.
   sec=[]
   if host:
    ri,ci=hosts[idx];j=ri//2;jp=ci//2;assert len({i,j,jp})==3
    rr=[k for k in range(s) if k not in (i,j)][:K]
    cc=[k for k in range(s) if k not in (i,jp)][:K]
    U[j,0]=rand(d);V[j,0]=rand(d);h0=(i-jp)%B;V[jp,h0]=rand(d);U[jp,h0]=rand(d)
    for k in range(s):
     if k in (i,j):continue
     u,v=zero(F[ri]) if k in rr else (rand(d),rand(d))
     U[k,0]=(U[j,0]+u)%p;V[k,0]=(V[j,(k-j)%B]+v)%p
    for k in range(s):
     if k in (i,jp):continue
     t=(i-k)%B;u,v=zero(F[ci]) if k in cc else (rand(d),rand(d))
     U[k,t]=(U[jp,t]+u)%p;V[k,t]=(V[jp,h0]+v)%p
    sec=[(ri,'row',0,rr),(ci,'col',h0,cc)]
   # Leading primary equations evaluated on actual differences and actual inverse bases.
   rows=[];ok=True
   for t in active:
    basis=np.stack([V[j,t]-V[i,(t+j-i)%B] for j in js],axis=1)
    W=inv(basis,p)
    if W is None:ok=False;break
    coef=W@E%p;selected=[k for k,j in enumerate(js) if (j,t) in selrow]
    if rank(coef[selected],p)!=K:ok=False;break
    M=np.zeros((K,Q),np.int64)
    for k,j in enumerate(js):
     h=(t+j-i)%B
     if h not in Aset:continue
     v=ev(U[j,t]-U[i,t],V[j,t]-V[i,h]);den=pow((h-t)%p,-1,p)
     M+=(coef[k]*den%p)[:,None]*v
    rows.append(M%p)
   if not ok:continue
   for h in active:
    basis=np.stack([U[j,(h+i-j)%B]-U[i,(h+i-j)%B] for j in js],axis=1)
    W=inv(basis,p)
    if W is None:ok=False;break
    coef=W@E%p;selected=[k for k,j in enumerate(js) if (j,(h+i-j)%B) in selcol]
    if rank(coef[selected],p)!=K:ok=False;break
    M=np.zeros((K,Q),np.int64)
    for k,j in enumerate(js):
     t=(h+i-j)%B
     if t not in Aset:continue
     v=ev(U[j,t]-U[i,t],V[j,t]-V[i,h]);den=pow((h-t)%p,-1,p)
     M+=(coef[k]*den%p)[:,None]*v
    rows.append(M%p)
   if not ok:continue
   M=np.concatenate(rows);assert not np.any(M@L[idx]%p)
   if rank(M,p)!=Q-R:continue
   for target,side,t0,sel in sec:
    j=target//2;ks=[k for k in range(s) if k!=j];T=np.zeros((K,Q),np.int64)
    if side=='row':
     W=inv(np.stack([V[k,t0]-V[j,(t0+k-j)%B] for k in ks],axis=1),p)
     if W is None:ok=False;break
     C=W@E%p
     for k in sel:
      h=(t0+k-j)%B;v=ev(U[k,t0]-U[j,t0],V[k,t0]-V[j,h]);den=pow((h-t0)%p,-1,p)
      T+=(C[ks.index(k)]*den%p)[:,None]*v
    else:
     W=inv(np.stack([U[k,(t0+j-k)%B]-U[j,(t0+j-k)%B] for k in ks],axis=1),p)
     if W is None:ok=False;break
     C=W@E%p
     for k in sel:
      t=(t0+j-k)%B;v=ev(U[k,t]-U[j,t],V[k,t]-V[j,t0]);den=pow((t0-t)%p,-1,p)
      T+=(C[ks.index(k)]*den%p)[:,None]*v
    T%=p
    assert not np.any(T@F[target]%p)
    if rank(T@L[target]%p,p)!=K:ok=False;break
   if not ok:continue
   break
  else:raise AssertionError(('host witness',d,K,p,idx))
  all_retries+=retry;all_primary+=Q-R;all_secondary+=len(sec)*K
  stored.append((idx,host,U,V,sec))
 print('RESERVED_ACTUAL_POLE_PASS',p,'a,m,K',2*s,m,K,'R,q',R,q,'primary',all_primary,'secondary',all_secondary,'core',sum(f.shape[1] for f in F),'total',all_primary+all_secondary+sum(f.shape[1] for f in F),'retries',all_retries,flush=True)
 assert all_primary+all_secondary+sum(f.shape[1] for f in F)==ncomp*Q

if __name__=='__main__':
 cases=[(4,1),(6,2),(7,2),(11,4),(12,5)]
 if len(sys.argv)>1:cases=[tuple(map(int,t.split(','))) for t in sys.argv[1:]]
 for p in (10007,10009):
  for d,K in cases:audit(d,K,p,1000+d+p)
 print('ALL_RESERVED_ACTUAL_POLE_AUDITS_PASS',flush=True)
