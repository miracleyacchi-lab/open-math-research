"""Mixed two-target rows overcome the parity obstruction of the flag limit."""
import numpy as np
from base import rank,null,matrix_data,direct

def run(p):
 a,b,c,r=5,10,13,25;s=a+b-2;D=a*b-r
 rng=np.random.default_rng(20261203+p)
 ids=[np.array([2*g,2*g+1]) for g in range(12)]+[np.array([24])]
 X,Y,V,U=matrix_data(a,b,r,p,rng)
 W=[null(np.vstack([U[i] for i in I]),p) for I in ids]
 assert [w.shape[1] for w in W]==[1]*12+[12]
 # For six sources, both gauge rows act on the singleton.
 # For remaining six, each two-row block acts on two one-dimensional targets.
 # Ensure no source is its own target: g=6..11 maps to (2j,2j+1) cyclic shift.
 targets=[(12,)]*6+[(2*j,2*j+1) for j in range(6)]
 # permutation to avoid self-targets in the second half
 from itertools import permutations
 for perm in permutations(range(6)):
  pairs=[(2*j,2*j+1) for j in perm]
  if all(g not in pair for g,pair in zip(range(6,12),pairs)):
   targets=[(12,)]*6+pairs;break
 Z0=np.eye(c,dtype=np.int64)[np.repeat(np.arange(c),[2]*12+[1])];Z1=np.zeros_like(Z0)
 for g,I in enumerate(ids[:12]):
  Z1[I[0],list(targets[g])]=1
 # use actual coker gauge rows (full here)
 L=[null(np.vstack([U[i] for i in I]).T,p).T for I in ids]
 A=np.block([[L[g]@np.vstack([Z1[i,h]*U[i] for i in ids[g]])@W[h]%p for h in range(c)] for g in range(c)])
 assert A.shape==(24,24);assert rank(A,p)==24
 trials=[]
 for eps in (1,2,3,5,7,11):
  actual=direct(X,Y,(Z0+eps*Z1)%p,p);trials.append((eps,actual))
  if actual==a*b*c:break
 assert actual==a*b*c
 print(dict(prime=p,shape=(a,b,c),r=r,flag_budget_obstruction='12 odd receiver demands, all 2-row chunks',mixed_first_order=rank(A,p),literal=actual,trials=trials,targets=targets),flush=True)
if __name__=='__main__':
 for p in (1009,1013):run(p)
