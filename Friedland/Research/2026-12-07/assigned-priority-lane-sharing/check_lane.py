"""Exact finite-field checks of lane schedules using one common collection of
actual head/tail factors per block.  No independent residual-plane draws.
"""
import numpy as np
from lanes import single_schedule,core_caps,core_marks,good
from scan import parameters,expected
from verify import rr,rank,inv,randmat,block,null

def family(t):
 d=4*t+3;m=12*t+21;s,r,h,k,W,e=parameters(d,m)
 assert t>=4 and (s,h,k,W,e)==(4*t+4,3*t+3,3,9*t+18,t)
 assert r==s*W+3 and h*h-k-e*W==6
 n=W//3;S=[{} for _ in range(n)];j=0;cap=n//2
 for l in range(3):
  p=min(s-j,cap)
  for i in range(p):
   S[2*i][j+i]=(0,[l]);S[2*i+1][j+i]=(1,[l])
  j+=p
 assert j==s
 return d,m,h,k,core_marks(h,k),[(3,a) for a in S],[[] for _ in range(s)]

def validate(d,m,h,k,marks,blocks,core):
 s,r,hh,kk,W,e=parameters(d,m);assert (h,k)==(hh,kk) and sum(B for B,S in blocks)==W
 A=h*h-k-e*W;seen=[0]*k;T=np.zeros((s,2),dtype=int);label=[None]*s
 for B,S in blocks:
  assert B>=2
  owners=set()
  for i,(j,L) in S.items():
   assert 0<=i<s and j in (0,1) and len(L)==len(set(L)) and L
   assert not (set(L)&owners);owners.update(L)
   T[i,j]+=B
   if label[i] is not None:assert label[i]==L
   label[i]=L
 for i,L in enumerate(core):
  for l in L:seen[l]+=1
  assert all(z<=1 for z in seen)
  if L:assert label[i] is None or set(L)<=set(label[i])
  if label[i] is None:c=0
  else:
   u=len({marks[l][0] for l in label[i]});v=len({marks[l][1] for l in label[i]});c=min(d,2*e+u+v)
  H=max(0,A+e*int(T[i].sum()));R=[max(0,H-c*int(b)) for b in T[i]];C,D=core_caps(h,marks,L)
  assert max(R)<=min(H,C) and sum(R)<=min(H,C)+D,(i,H,R,C,D)

def limit_block(d,h,k,B,active,marks,keep,p,rng):
 s=d+1;Q=len(keep)
 for trial in range(50):
  heads=[randmat(rng,B,p) for _ in range(2*s)]
  P=np.stack([z[0] for z in heads[:s]]);Pi=np.stack([z[1] for z in heads[:s]])
  Z=np.stack([z[0] for z in heads[s:]]);Zi=np.stack([z[1] for z in heads[s:]])
  U=rng.integers(p,size=(s,B,h),dtype=np.int64);V=rng.integers(p,size=(s,B,h),dtype=np.int64)
  tau=np.stack([rng.choice(np.arange(3,p),B,replace=False) for _ in range(s)])
  out=[];ok=True
  for i in range(s):
   A=np.zeros((2*d*B,2*h*B),np.int64);D=np.zeros((2*d*B,2*Q),np.int64);row=0
   coll=i in active
   if coll:sc,labels=active[i]
   for j in range(s):
    if j==i:continue
    a0=Pi[i]@P[j]%p;b0=Zi[i]@Z[j]%p
    for t in range(B):
     a=a0[:,t];b=b0[:,t];u=(U[j,t]-a@U[i])%p;v=(V[j,t]-b@V[i])%p
     ev=np.outer(u,v).ravel()[keep]%p
     aa=(a[:,None]*v).ravel()%p;bb=(b[:,None]*u).ravel()%p
     ta=(a*tau[i])[:,None]*v;tb=(b*tau[i])[:,None]*u
     if coll:
      # regularized limit: sums equal zero, weighted sums equal f(U,V)
      A[row,:h*B]=aa;A[row,h*B:]=bb
      A[row+1,:h*B]=ta.ravel()%p;A[row+1,h*B:]=tb.ravel()%p
      D[row+1,sc*Q:(sc+1)*Q]=ev
     else:
      # F(1,0)=2f0-f1 and F(0,1)=f1-f0
      A[row,:h*B]=-ta.ravel()%p;A[row,h*B:]=-tb.ravel()%p
      A[row+1,:h*B]=aa;A[row+1,h*B:]=bb
      D[row,:Q]=-2*ev%p;D[row,Q:]=ev
      D[row+1,:Q]=ev;D[row+1,Q:]=-ev%p
     row+=2
   C=inv(A[:2*h*B],p)
   if C is None:ok=False;break
   S=C@D[:2*h*B]%p
   assert not np.any((A[:2*h*B]@S-D[:2*h*B])%p)
   rows=[(A[2*h*B:]@S-D[2*h*B:])%p]
   if coll:
    phi=S[:h*B].reshape(B,h,2*Q);psi=S[h*B:].reshape(B,h,2*Q)
    for l in labels:
     u,v=marks[l];rows.append(Pi[i].T@phi[:,v,:]%p);rows.append(Zi[i].T@psi[:,u,:]%p)
   out.append(np.concatenate(rows))
  if ok:return out,trial
 raise AssertionError('simultaneous pure strip open failed')

def core_rows(i,marks,owned,keep,p,rng,h):
 Q=len(keep);idx={x:j for j,x in enumerate(keep)};rows=[]
 lam=rng.choice(np.arange(3,p),len(owned),replace=False)
 for a,l in zip(lam,owned):
  u,v=marks[l];cells=set([b*h+v for b in range(h)]+[u*h+b for b in range(h)])
  for cell in sorted(cells):
   if cell not in idx:continue
   j=idx[cell];row=np.zeros(2*Q,np.int64);row[j]=2-a;row[j+Q]=a-1;rows.append(row%p)
 return np.array(rows,dtype=np.int64).reshape(-1,2*Q)

def verify_limit(d,m,h,k,marks,blocks,core,p):
 validate(d,m,h,k,marks,blocks,core);s=d+1;keep=np.array([i*h+j for i in range(h) for j in range(h) if (i,j) not in set(marks)],dtype=np.int64);Q=len(keep)
 rng=np.random.default_rng(818181+d*1000+m+p)
 for trial in range(4):
  rows=[[] for _ in range(s)];retry=0
  for B,S in blocks:
   out,n=limit_block(d,h,k,B,S,marks,keep,p,rng);retry+=n
   for i,R in enumerate(out):rows[i].append(R)
  ranks=[];pr=[]
  for i in range(s):
   A=np.concatenate(rows[i]);pr.append(rank(A,p));C=core_rows(i,marks,core[i],keep,p,rng,h);ranks.append(rank(np.concatenate([A,C]),p))
  print('LANE_LIMIT',p,'a,m',2*s,m,'h,k',h,k,'blocks',len(blocks),'max_simultaneous',max(len(S) for _,S in blocks),'head',sum(pr),'final',sum(ranks),'need',2*s*Q,'retries',retry,'trial',trial,flush=True)
  if min(ranks)==2*Q:return
 raise AssertionError('limit rank')

def verify_actual(d,m,h,k,marks,blocks,core,p):
 s=d+1;keep=np.array([i*h+j for i in range(h) for j in range(h) if (i,j) not in set(marks)],dtype=np.int64);Q=len(keep)
 rng=np.random.default_rng(97131+d*100+m+p)
 for trial in range(5):
  amp=rng.integers(1,p,size=(s,k),dtype=np.int64);lam=np.stack([rng.choice(np.arange(3,p),k,replace=False) for _ in range(s)])
  used=[set() for _ in range(s)];pr=[[] for _ in range(s)];mi=[[] for _ in range(s)];retries=0
  for B,S in blocks:
   P,M,z=block(d,h,k,B,p,rng,used,lam,keep,marks,amp);retries+=z
   for i in range(s):pr[i].append(P[i]);mi[i].append(M[i])
  kernels=[null(np.concatenate(pr[i]),p,2*Q) for i in range(s)];dims=[N.shape[1] for N in kernels];need=sum(dims)
  J=np.concatenate([np.concatenate(mi[i])@kernels[i]%p for i in range(s)],axis=1)
  idx={x:i for i,x in enumerate(keep)};rows=[]
  for l,(u,v) in enumerate(marks):
   for cell in sorted(set([b*h+v for b in range(h)]+[u*h+b for b in range(h)])):
    if cell not in idx:continue
    j=idx[cell];rows.append(np.concatenate([amp[i,l]*(N[j]+lam[i,l]*N[Q+j])%p for i,N in enumerate(kernels)]))
  C=np.array(rows,dtype=np.int64).reshape(-1,need);rh=rank(J,p);ra=rank(np.concatenate([J,C]),p)
  print('LANE_ACTUAL',p,'a,m',2*s,m,'head',rh,'final',ra,'need',need,'retries',retries,'trial',trial,flush=True)
  if ra==need:return
 raise AssertionError('actual compressed rank')

if __name__=='__main__':
 import sys
 cases=[(5,13),(5,14),(5,16),(6,19),(7,26),(7,27),(8,18),(11,24)]
 for p in (1009,1013):
  for d,m in cases:
   h,k,marks,blocks,core=single_schedule(d,m)
   verify_limit(d,m,h,k,marks,blocks,core,p)
   verify_actual(d,m,h,k,marks,blocks,core,p)
  if '--family' in sys.argv:
   d,m,h,k,marks,blocks,core=family(4);verify_limit(d,m,h,k,marks,blocks,core,p);verify_actual(d,m,h,k,marks,blocks,core,p)
 print('ALL_LANE_CHECKS_PASS',flush=True)
