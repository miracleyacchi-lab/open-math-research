from pathlib import Path
import sys
base=Path(__file__).resolve().parent;sys.path[:0]=[str(base/'../h3_g49'),str(base/'../h3_g41'),str(base/'../h3_g39')]
import poolcheck as L
np=L.np;P=L.P;rank=L.rank;kernel=L.kernel
from collections import Counter
def probe(M,K,d,seed):
 rng=np.random.default_rng(seed);c=M*(d+1);lam,r=divmod(c,K);ell=lam+1
 if not r:return None
 t=rng.choice(np.arange(1,P),M,replace=False);v=rng.integers(0,P,M,dtype=np.int64);Y=rng.integers(0,P,(K,M),dtype=np.int64)
 Q=np.vstack((np.ones(M,dtype=np.int64),rng.integers(0,P,(M-d-1,M),dtype=np.int64)))
 W=kernel(Q);D=(Y@W%P).T
 if W.shape[1]!=d or rank(D)!=d:return None
 rows=L.raw(np.vstack((Y,np.zeros((M-d,M),dtype=np.int64))),t,v,[Q])
 if rows is None:return None
 Z=rng.integers(0,P,(M,ell),dtype=np.int64);mat=L.matrix(rows,Z)
 A=np.zeros((d,K,ell),dtype=np.int64);A[:,:,-1]=D
 rank0=rank(mat);rank1=rank(np.vstack((mat,A.reshape(d,-1))))
 return rank0,rank1,c,min(c+d,K*ell),ell
if __name__=='__main__':
 co=Counter();bad=[]
 for M in range(3,31):
  for K in range(3,M):
   for d in range(1,K-1):
    if M*(d+1)%K==0:continue
    x=probe(M,K,d,((M*100+K)*100+d))
    if x is None:continue
    if x[0:2]!=x[2:4]:
     for j in range(1,6):
      y=probe(M,K,d,((M*100+K)*100+d)+j*999)
      if y and y[:2]==y[2:4]:x=y;break
    co['tests']+=1
    if x[:2]!=x[2:4]:
     co['bad']+=1;bad.append((M,K,d,x));print('BAD',bad[-1],flush=True)
    else:co['pass']+=1
  print(M,co,flush=True)
 print('END',co,bad)
