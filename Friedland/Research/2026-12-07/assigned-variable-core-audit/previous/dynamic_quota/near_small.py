"""Finite exception certificates using exact actual rectangular-strip reduction."""
import numpy as np
from dynamic import parameters
from verify import block,rank,null

def run(t,p):
 d=3*t;m=6*t+3;s,r,h,k,W,e,A=parameters(d,m)
 assert h==k==2*t+1 and W==4*t+2 and r*(m+d)==s*m*m
 marks=[(j,j) for j in range(h)];keep=np.array([i*h+j for i in range(h) for j in range(h) if i!=j],np.int64);Q=len(keep)
 # Even W, arbitrary width-two blocks; actual slopes are independent, no pole assumption.
 widths=[2]*(W//2);rng=np.random.default_rng(20261207+p+1000*t)
 for trial in range(5):
  lam=np.stack([rng.choice(np.arange(3,p),k,replace=False) for _ in range(s)]);amp=rng.integers(1,p,size=(s,k),dtype=np.int64)
  used=[set() for _ in range(s)];pr=[[] for _ in range(s)];mi=[[] for _ in range(s)];retry=0
  for B in widths:
   P,M,z=block(d,h,k,B,p,rng,used,lam,keep,marks,amp);retry+=z
   for i in range(s):pr[i].append(P[i]);mi[i].append(M[i])
  N=[null(np.concatenate(pr[i]),p,2*Q) for i in range(s)]
  assert all(n.shape[1]==2*A for n in N)
  J=np.concatenate([np.concatenate(mi[i])@N[i]%p for i in range(s)],axis=1);idx={x:j for j,x in enumerate(keep)};rows=[]
  for l in range(k):
   for cell in sorted(set([b*h+l for b in range(h) if b!=l]+[l*h+b for b in range(h) if b!=l])):
    j=idx[cell];rows.append(np.concatenate([amp[i,l]*(N[i][j]+lam[i,l]*N[i][Q+j])%p for i in range(s)]))
  C=np.array(rows,dtype=np.int64);M=np.concatenate([J,C]);assert M.shape==(2*s*A,2*s*A)
  rr=rank(M,p);print('NEAR_SMALL',p,'t',t,'a,m,r',2*s,m,r,'matrix',M.shape,'rank',rr,'retry',retry,'trial',trial,flush=True)
  if rr==len(M):return
 raise AssertionError('finite exception not certified')
if __name__=='__main__':
 import sys
 ts=[1,2,3,4,6] if len(sys.argv)==1 else [int(t) for t in sys.argv[1:]]
 for p in (1009,1013):
  for t in ts:run(t,p)
 print('ALL_NEAR_SMALL_PASS',flush=True)
