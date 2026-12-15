"""Check the exact polynomial divisibility/leading coefficient system, without numeric roots."""
from pathlib import Path
import sys
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base))
from augmented import layout,L
np=L.np;P=L.P;rank=L.rank
from collections import Counter
def check(M,K,d,rng):
 x=layout(M,K,d)
 if x is None:return
 ell,b,delta=x;q,v=divmod(M+1,ell)
 deg=np.array([q]*(ell-v)+[q+1]*v,dtype=int);r=ell-v if v else 0;deg[r]-=1
 assert min(deg)>=1 and sum(deg)==M
 shift=(np.arange(ell)+v)%ell
 scale=rng.integers(1,P,ell,dtype=np.int64)
 # unknown G coefficients for all bins; derivative extra constraint is removal of top G_r coefficient.
 mats=[];counts=[]
 for i,cols in enumerate(b):
  w=len(cols)
  terms=[(j,k) for j in range(ell) for k in range(max(0,w-int(deg[j])-(i<d and j==r)))]
  mat=np.zeros((w,ell,len(terms)),dtype=np.int64)
  for s,(j,k) in enumerate(terms):
   mat[k,j,s]=1;mat[k+deg[j],shift[j],s]=scale[j]
  mats.append(mat);counts.append(len(terms))
 starts=np.cumsum([0]+counts);constraints=[]
 for i in range(d):
  if b[i][-1]!=b[i+1][0]:continue
  block=np.zeros((ell,starts[-1]),dtype=np.int64)
  block[:,starts[i]:starts[i+1]]=mats[i][-1]
  block[:,starts[i+1]:starts[i+2]]=-mats[i+1][0]
  constraints.extend(block)
 rk=rank(np.array(constraints).reshape(len(constraints),starts[-1])) if constraints and starts[-1] else 0
 tailcols=K-1-b[-1][-1]
 null=starts[-1]-rk+tailcols*ell
 assert null==max(0,delta-d),(M,K,d,ell,v,q,counts,rk,null,delta-d)
 return delta,d,v
if __name__=='__main__':
 rng=np.random.default_rng(5153);co=Counter()
 for _ in range(2000):
  M=int(rng.integers(4,75));K=int(rng.integers(3,M));d=int(rng.integers(1,K-1))
  a=check(M,K,d,rng)
  if a is None:continue
  delta,d,v=a;co['pass']+=1;co['tail']+=delta>d;co['short']+=delta<d;co['exact']+=delta==d
  co['v0']+=v==0;co['v1']+=v==1
 print('PASS',co,flush=True)
