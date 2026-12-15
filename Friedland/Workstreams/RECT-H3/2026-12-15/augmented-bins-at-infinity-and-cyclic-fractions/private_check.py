from pathlib import Path
import sys
base=Path(__file__).resolve().parent
sys.path[:0]=[str(base/'../h3_g49'),str(base/'../h3_g41'),str(base/'../h3_g39')]
import bincheck as L
np=L.np;P=L.P;rank=L.rank;inv=L.inv
def test(n,a,seed):
 K=n*a+1;d=n-1;M=K+d-1;rng=np.random.default_rng(seed)
 assert M==n*(a+1)-1
 t=rng.choice(np.arange(1,P),M,replace=False);Pc,V=L.monic(t);Vi=inv(V)
 # standard coefficient blocks in E: short ordinary, d long derivative
 E=np.eye(M,dtype=np.int64);C=E.copy();C[:,:a]=E[:,:a]@inv(Pc[:a,:a])%P
 marks=[a+(j+1)*(a+1)-1 for j in range(d)];W=Vi[:,marks]
 assert not np.any(W.sum(axis=0)%P)
 proj=rng.integers(0,P,(K,M),dtype=np.int64);Z=np.zeros((M,n),dtype=np.int64)
 at=0
 for i in range(n):
  size=a+1 if i<n-1 else a
  Z[at:at+size,i]=1;at+=size
 Z[0,-1]=1
 assert at==M
 u=a+1;v=L.ppow(t,u);DD=np.zeros((M,M),dtype=np.int64)
 for i in range(M):
  for j in range(M):
   DD[i,j]=(int(v[j]-v[i])*pow(int(t[j]-t[i])%P,-1,P))%P if i!=j else u*pow(int(t[i]),u-1,P)%P
 for eps in (7,11,19,31):
  CC=C.copy();CC[:,a:]=CC[:,a:]*eps%P
  Y=proj@CC%P@V%P
  rows=np.concatenate((Y.T[:,None,:],((Y[None,:,:]*DD[:,None,:])@W%P).transpose(0,2,1)),axis=1)
  mat=np.einsum('ijk,il->ijkl',rows,Z).reshape(M*n,K*n)%P
  if rank(mat)==K*n:return True
 return False
if __name__=='__main__':
 c=0
 for n in range(3,12):
  for a in range(1,7):
   assert test(n,a,5119+n*100+a),(n,a)
   c+=1
 print('PASS',c)
