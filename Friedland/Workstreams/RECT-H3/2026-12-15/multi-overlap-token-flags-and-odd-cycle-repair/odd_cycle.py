"""Actual fixed-quotient odd alternating cycle, off-diagonal Schur repair."""
from merge import np,P,L,rk
from pathlib import Path
import sys
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base/'../h3_g49'))
import poolcheck as PL
ker=PL.kernel;rank=PL.rank
def test(k,s,seed):
 rng=np.random.default_rng(seed);B=2*k;Pg=rng.integers(0,P,(k,B),dtype=np.int64)
 rows=[];zs=[];deps=[];nulls=[]
 for h in range(s):
  for tr in range(20):
   Ph=rng.integers(0,P,(k,B),dtype=np.int64);Pf=rng.integers(0,P,(k-1,B),dtype=np.int64)
   Y0=ker(Ph)@rng.integers(0,P,(k,k),dtype=np.int64)%P;gm=(Pf@Y0%P)[0]
   if rank(Y0)!=k or not min(gm):continue
   Y0=Y0*np.array([pow(int(x),P-2,P) for x in gm])[None,:]%P
   Y=Pg@Y0%P;Q=Pf@Y0%P;W=ker(Q)
   if rank(Y)!=k or W.shape!=(k,1):continue
   t=np.arange(1,k+1);v=rng.integers(0,P,k,dtype=np.int64);R=PL.raw(np.vstack((Y,np.zeros((k-1,k),dtype=np.int64))),t,v,[Q])
   if R is None:continue
   Z=rng.integers(0,P,(k,2),dtype=np.int64);A=PL.matrix(R,Z)
   if rank(A)!=2*k-1:continue
   l=ker(A.T);r=ker(A)
   if l.shape!=(2*k,1) or r.shape!=(2*k,1) or rank(r.reshape(k,2))!=2:continue
   rows.append(R);zs.append(Z);deps.append(l[:,0]);nulls.append(r[:,0]);break
  else:raise AssertionError(k)
 # Pick actual cross z perturbation on each source giving a nonzero
 # first-order Schur entry, all coefficients exact.
 cross=[]
 for i in range(s):
  for tr in range(20):
   zz=rng.integers(0,P,(k,2),dtype=np.int64)
   a=int(deps[i]@PL.matrix(rows[i],zz)%P@nulls[(i+1)%s]%P)
   if a:cross.append((zz,a));break
  else:raise AssertionError((k,i))
 for ep in (1,2,3,7,11):
  out=[]
  for i in range(s):
   z=np.zeros((k,2*s),dtype=np.int64);z[:,2*i:2*i+2]=zs[i]
   j=(i+1)%s;z[:,2*j:2*j+2]=ep*cross[i][0]%P
   out.append(PL.matrix(rows[i],z))
  r=rk(np.vstack(out))
  if r==2*k*s:return k,s,2*k*s-s,r,[x[1] for x in cross],ep
 raise AssertionError((k,s))
if __name__=='__main__':
 for k in range(3,18,2):
  for s in (3,4,5):print(test(k,s,52520000+k*100+s),flush=True)
 print('PASS 24',flush=True)
