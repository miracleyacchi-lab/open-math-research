from pathlib import Path
import sys
base=Path(__file__).resolve().parent
sys.path[:0]=[str(base/'../h3_g49'),str(base/'../h3_g41'),str(base/'../h3_g39')]
import bincheck as L
np=L.np;P=L.P;rank=L.rank;inv=L.inv
from collections import Counter
def layout(M,K,d):
 c=M*(d+1);lam,r=divmod(c,K)
 if not r:return
 ell=lam+1;b=[];left=0
 for j in range(d):
  end=left+M+1
  b.append(list(range(left//ell,(end-1)//ell+1)));left=end
 end=min(left+M,K*ell)
 b.append(list(range(left//ell,(end-1)//ell+1)))
 return ell,b, K*ell-c
def plan(M,K,d):
 info=layout(M,K,d)
 if info is None:return
 ell,b,delta=info
 widths=sum(map(len,b));u=max(map(len,b[:-1]))
 if widths<=M:return b[-1],sorted([(x,False) for x in b[:-1]],key=lambda z:len(z[0]),reverse=True),False
 if widths!=M+1:return
 for j in range(d-1):
  a,c=b[j:j+2]
  if a[-1]!=c[0] or len(c)!=u:continue
  if len(a)==u:
   left=[(x,False) for k,x in enumerate(b[:-1]) if k not in (j,j+1)]
   return b[-1],[(a,False),(c,True)]+left,True
  if len(a)==u-1:
   prior=next((i for i,x in enumerate(b[:-1]) if i not in (j,j+1) and len(x)==u),None)
   if prior is not None:
    left=[(x,False) for k,x in enumerate(b[:-1]) if k not in (prior,j,j+1)]
    return b[-1],[(b[prior],False),(a,False),(c,True)]+left,True

 # Third merge: two shorter derivative blocks, leakage at second is
 # an internal coefficient of first (zero in augmented module for q>=2).
 if '--baseline' not in sys.argv and (M+1)//ell>=2:
  for j in range(d-1):
   a,c=b[j:j+2]
   if a[-1]!=c[0] or len(a)!=u-1 or len(c)!=u-1:continue
   prior=next((i for i,x in enumerate(b[:-1]) if i not in (j,j+1) and len(x)==u),None)
   if prior is not None:
    left=[(x,False) for k,x in enumerate(b[:-1]) if k not in (prior,j,j+1)]
    return b[-1],[(b[prior],False),(a,False),(c,True)]+left,True

def spec(M,K,d,rng):
 info=layout(M,K,d)
 if info is None:return
 ell,bb,delta=info
 pl=plan(M,K,d)
 if pl is None:return
 ordinary,der,merged=pl;u=max(len(b) for b,o in der);t=rng.choice(np.arange(1,P),M,replace=False)
 Pc,V=L.monic(t);Vi=inv(V)
 Z=rng.integers(0,P,(M,ell),dtype=np.int64);zstar=rng.integers(0,P,ell,dtype=np.int64)
 E=np.eye(K,dtype=np.int64);oc=len(ordinary)
 G=np.zeros((K,M),dtype=np.int64);G[:,:oc]=E[:,ordinary]@inv(Pc[:oc,:oc])%P
 end=oc;marks=[]
 for b,overlap in der:
  if overlap:end-=1
  G[:,end:end+len(b)]=E[:,b];end+=len(b);marks.append(end-1)
 assert len(marks)==d and min(marks)>=u
 Q=V[[k for k in range(1,M) if k not in marks]];W=Vi[:,marks];F=np.vstack((np.ones((1,M),dtype=np.int64),Q))
 assert rank(F)==M-d and not np.any(F@W%P)
 v=L.ppow(t,u);dd=np.empty((M,M),dtype=np.int64)
 for i in range(M):
  for j in range(M):
   dd[i,j]=(int(v[j]-v[i])*pow(int(t[j]-t[i])%P,-1,P))%P if i!=j else u*pow(int(t[i]),u-1,P)%P
 ideal=[]
 for b in bb:
  for i in range(M):
   ideal.append(np.outer(E[:,b]@np.array([pow(int(t[i]),e,P) for e in range(len(b))],dtype=np.int64)%P,Z[i]).ravel()%P)
 for b in bb[:-1]:ideal.append(np.outer(E[:,b[-1]],zstar).ravel()%P)
 target=min(M*(d+1)+d,K*ell)
 if rank(ideal)!=target:return False
 for ep in (7,11,19,37,71):
  G2=G.copy();s=oc
  exponents=[];power=d
  for k,(b,overlap) in enumerate(der):
   if overlap:exponents.append(exponents[-1])
   else:exponents.append(power);power-=1
  for k,(b,overlap) in enumerate(der):
   if overlap:s-=1
   start=s+int(overlap)
   G2[:,start:s+len(b)]=G2[:,start:s+len(b)]*pow(ep,exponents[k],P)%P;s+=len(b)
  Y=G2@V%P;D=Y@W%P
  rows=[]
  for i in range(M):
   ids=[k for k in range(M) if k!=i]
   H=(Q[:,ids]-Q[:,i,None])%P
   assert rank(H)==M-d-1
   for k in range(d):
    w=W[:,k];assert not np.any((F[:,ids]@w[ids]+w[i]*F[:,i])%P)
    actual=(Y[:,ids]@(w[ids]*dd[i,ids]%P)+Y[:,i]*int(w[i]*dd[i,i]%P))%P
    algebra=G2@(V@(w*dd[i]%P)%P)%P
    assert np.array_equal(actual,algebra)
    rows.append(np.outer(actual,Z[i]).ravel()%P)
   rows.append(np.outer(Y[:,i],Z[i]).ravel()%P)
  extra=[np.outer(D[:,k],zstar).ravel()%P for k in range(d)]
  if rank(np.vstack((rows,extra)))==target:
   return True
 return False
if __name__=='__main__':
 rng=np.random.default_rng(5107);co=Counter()
 for _ in range(1200):
  M=int(rng.integers(4,36));K=int(rng.integers(3,M));d=int(rng.integers(1,K-1))
  if _%2==0 and d>=2:M=K+d-1
  x=layout(M,K,d)
  if x is None or plan(M,K,d) is None:continue
  for j in range(10):
   ans=spec(M,K,d,rng)
   if ans:break
  assert ans,(M,K,d,x)
  co['tests']+=1;co['merged']+=plan(M,K,d)[2];co['tight']+=sum(map(len,x[1]))==M;co['short final']+=x[2]<d;co['exact final']+=x[2]==d;co['tail']+=x[2]>d
  co['zero virtual remainder']+=(M+1)%x[0]==0
  co['one virtual remainder']+=(M+1)%x[0]==1
  co['retried']+=j
 print('PASS',co,flush=True)
