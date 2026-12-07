"""Exact finite-field checks of new schedules, including actual rate powers."""
import numpy as np
from dynamic import *
from check_lane import limit_block,core_rows
from verify import rank,null
from actual_block import block

def verify(d,m,p):
 cap,B,T,Z=min((v[0],B,v[1],v[2]) for B in (2,3,4) if (v:=bound(d,m,B)) is not None)
 h,k,marks,blocks,core=schedule(d,m,B,T,Z);s=d+1;P,Q=priorities(k,blocks,core)
 keep=np.array([i*h+j for i in range(h) for j in range(h) if (i,j) not in set(marks)],dtype=np.int64);n=len(keep)
 rng=np.random.default_rng(91837+d*1000+m+p);limitrows=[[] for _ in range(s)];retries=0
 for W,S in blocks:
  out,z=limit_block(d,h,k,W,S,marks,keep,p,rng);retries+=z
  for i,M in enumerate(out):limitrows[i].append(M)
 head=sum(rank(np.concatenate(rows),p) for rows in limitrows)
 final=sum(rank(np.concatenate(rows+[core_rows(i,marks,core[i],keep,p,rng,h)]),p) for i,rows in enumerate(limitrows))
 dc=2*s*n-final;assert dc<=cap,(d,m,p,dc,cap)
 print('LIMIT',p,2*s,m,'bound',cap,'observed',dc,'head',head,'final',final,'retries',retries,flush=True)
 # Genuine finite nonzero eps and fixed priority powers for every block.
 # All mixed factors use the SAME eps and alpha, all actual slopes distinct per pair.
 for trial in range(5):
  eps=int(rng.integers(2,p-1));amp=np.array([[pow(eps,x,p) for x in row] for row in P],dtype=np.int64)
  lam=np.stack([rng.choice(np.arange(3,p),k,replace=False) for _ in range(s)])
  used=[set() for _ in range(s)];pr=[[] for _ in range(s)];mi=[[] for _ in range(s)];retries=0
  for b,(W,S) in enumerate(blocks):
   tau=[]
   for i in range(s):
    if i not in S:
     vals=rng.choice(np.array([x for x in range(p) if x not in used[i]]),W,replace=False)
    else:
     theta=1+S[i][0];rate=pow(eps,Q[b][i],p)
     # choose distinct nonzero kappa; exact tau=theta+eps^rate_power*kappa
     ks=rng.choice(np.array([x for x in range(1,p) if (theta+rate*x)%p not in used[i]]),W,replace=False)
     vals=(theta+rate*ks)%p
    assert len(set(vals.tolist()))==W and not (set(vals.tolist())&used[i]);tau.append(vals)
   tau=np.array(tau,dtype=np.int64)
   pp,mm,z=block(d,h,k,W,p,rng,used,lam,keep,marks,amp,tau);retries+=z
   for i in range(s):pr[i].append(pp[i]);mi[i].append(mm[i])
  K=[null(np.concatenate(pr[i]),p,2*n) for i in range(s)];need=sum(x.shape[1] for x in K)
  J=np.concatenate([np.concatenate(mi[i])@K[i]%p for i in range(s)],axis=1)
  idx={x:i for i,x in enumerate(keep)};rows=[]
  for l,(u,v) in enumerate(marks):
   for cell in sorted(set([b*h+v for b in range(h)]+[u*h+b for b in range(h)])):
    if cell not in idx:continue
    j=idx[cell];rows.append(np.concatenate([amp[i,l]*(K[i][j]+lam[i,l]*K[i][n+j])%p for i in range(s)]))
  C=np.array(rows,dtype=np.int64).reshape(-1,need);rh=rank(J,p);ra=rank(np.concatenate([J,C]),p);dc=need-ra
  print('ACTUAL_POWER',p,2*s,m,'eps',eps,'bound',cap,'G',divisor(d,m),'observed',dc,'head',rh,'need',need,'retries',retries,'trial',trial,flush=True)
  if dc<=cap and (cap>=divisor(d,m) or dc==0):return
 raise AssertionError('actual rank target')

if __name__=='__main__':
 import sys
 cases=[(4,16),(5,15),(5,25),(6,21),(7,21),(8,40),(10,35),(12,27)]
 for p in (1009,1013):
  for d,m in cases:verify(d,m,p)
 print('ALL_DYNAMIC_QUOTA_RANK_CHECKS_PASS',flush=True)
