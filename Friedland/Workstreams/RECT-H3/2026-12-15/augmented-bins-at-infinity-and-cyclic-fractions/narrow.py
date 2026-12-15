from pathlib import Path
import sys,importlib.util
base=Path(__file__).resolve().parent;sys.path.insert(0,str(base/'../h3_g49'))
import poolcheck as L
sp=importlib.util.spec_from_file_location('fast',base/'../h3_g50/fast_literal.py');fast=importlib.util.module_from_spec(sp);sp.loader.exec_module(fast)
np=L.np;P=L.P;rank=L.rank
from collections import Counter
def fast_rank(A):
 if min(A.shape)<140:return rank(A)
 return fast.fast_rank(A)
def witness(M,K,d,seed):
 rng=np.random.default_rng(seed);n=d+1;c=M*n;lam,r=divmod(c,K);ell=lam+1
 # W in ones kernel, true full quotient row span chosen as annihilator of W.
 W=rng.integers(0,P,(M-1,d),dtype=np.int64);W=np.vstack((W,-W.sum(axis=0)%P))
 if rank(W)!=d:return
 Y=rng.integers(0,P,(K,M),dtype=np.int64);D=Y@W%P
 if rank(Y)!=K or rank(D)!=d:return
 Q=L.kernel(W.T).T
 assert Q.shape==(M-d,M) and np.all(Q@W%P==0)
 assert rank(np.vstack((np.ones(M,dtype=np.int64),Q)))==M-d
 tt=rng.choice(np.arange(1,P),M,replace=False);v=rng.integers(0,P,M,dtype=np.int64)
 diff=(tt[None,:]-tt[:,None])%P;idf=np.zeros((M,M),dtype=np.int64)
 vals=np.array([0]+[pow(i,P-2,P) for i in range(1,P)],dtype=np.int64)
 dd=(v[None,:]-v[:,None])*vals[diff]%P
 rows=np.concatenate((Y.T[:,None,:],((Y[None,:,:]*dd[:,None,:])@W%P).transpose(0,2,1)),axis=1)
 Z=rng.integers(0,P,(M,ell),dtype=np.int64)
 # genuine normalized rows from actual W and Q; diagonal set zero (ordinary multiple).
 full=L.matrix(rows,Z);private=L.matrix(rows,Z[:,:lam]);aug=np.zeros((d,K,ell),dtype=np.int64);aug[:,:,-1]=D.T
 x=(fast_rank(private),fast_rank(full),fast_rank(np.vstack((full,aug.reshape(d,-1)))))
 expect=(K*lam,c,min(c+d,K*ell))
 return x,expect
if __name__=='__main__':
 co=Counter()
 for d in range(2,9):
  for K in range(d+2,(d+1)**2):
   M=K+d-1;c=M*(d+1)
   if c%K==0:continue
   for retry in range(6):
    seed=51910000+10000*d+10*K+retry
    x=witness(M,K,d,seed)
    if x and x[0]==x[1]:break
   assert x and x[0]==x[1],(M,K,d,x)
   print(M,K,d,seed,*x[0],flush=True)
   co['certified']+=1;co['retry']+=retry
  print('finished d',d,co,flush=True)
 print('PASS',co,flush=True)
