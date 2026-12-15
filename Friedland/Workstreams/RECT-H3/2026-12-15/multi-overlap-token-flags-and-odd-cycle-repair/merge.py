"""G52 arbitrary ordinary-bin choice and multiple split overlaps."""
from pathlib import Path
import sys, importlib.util
base=Path(__file__).resolve().parent
sys.path[:0]=[str(base/'../h3_g51'),str(base/'../h3_g49'),str(base/'../h3_g41'),str(base/'../h3_g39')]
import augmented as A
from gate import bins
import bincheck as L
np=L.np;P=L.P;rank=L.rank;inv=L.inv
sp=importlib.util.spec_from_file_location('fast',base/'../h3_g50/fast_literal.py');fast=importlib.util.module_from_spec(sp);sp.loader.exec_module(fast)
def rk(X):
 X=np.array(X,dtype=np.int64)
 return fast.fast_rank(X) if min(X.shape)>=140 else rank(X)
def original_layout(M,K,d,ell,p=None):
 p=M if p is None else p
 if ell>=p or d==0 or d+1>=K:return
 a=min(p,(K*ell+d)//(d+1))
 b=[list(range(i//ell,(min(i+a,K*ell)-1)//ell+1)) for i in range(0,min((d+1)*a,K*ell),a)]
 return b,a
def multi_plan(b):
 # Last bin ordinary; natural split runs, start first with longest derivative.
 u=max(map(len,b[:-1]));j=next(j for j,x in enumerate(b[:-1]) if len(x)==u)
 runs=[];run=[]
 for i,x in enumerate(b[:-1]):
  if i==j or not run or run[-1][-1]!=x[0]:
   if run:runs.append(run)
   run=[]
  run.append(x)
 if run:runs.append(run)
 j=next(i for i,x in enumerate(runs) if x[0]==b[j]);runs=[runs[j]]+runs[:j]+runs[j+1:]
 return b[-1],[(x,k>0) for run in runs for k,x in enumerate(run)]
def plan(M,b,q,aug=False):
 width=sum(map(len,b))
 if len(b)<2:return
 if width<=M:return b[-1],[(x,False) for x in sorted(b[:-1],key=len,reverse=True)]
 if q>=2:
  pp=multi_plan(b)
  if len(pp[0])+sum(len(x)-o for x,o in pp[1])<=M:return pp
 if aug:return
 # For a single required merge, choose the ordinary bin anywhere.
 if width!=M+1:return
 for o in range(len(b)):
  der=[i for i in range(len(b)) if i!=o];u=max(len(b[i]) for i in der)
  for i in range(len(b)-1):
   if i==o or i+1==o or b[i][-1]!=b[i+1][0] or len(b[i+1])!=u:continue
   prior=[]
   if len(b[i])!=u:
    kk=next((k for k in der if k not in (i,i+1) and len(b[k])==u),None)
    if kk is None or len(b[i])!=u-1:continue
    prior=[kk]
   return b[o],[(b[k],False) for k in prior]+[(b[i],False),(b[i+1],True)]+[(b[k],False) for k in der if k not in prior+[i,i+1]]
def test(M,K,d,ell,p,aug,rng):
 if aug:
  x=A.layout(M,K,d)
  if x is None:return
  ell,b,_=x;a=M+1
 else:
  x=original_layout(M,K,d,ell,p)
  if x is None:return
  b,a=x
 pp=plan(M,b,a//ell,aug)
 if pp is None:return
 ordinary,der=pp
 u=max(len(x) for x,o in der);oc=len(ordinary)
 assert len(der)<=d and len(der[0][0])==u
 cost=oc+sum(len(x)-o for x,o in der);assert cost<=M
 t=rng.choice(np.arange(1,P),M,replace=False);Pc,V=L.monic(t);Vi=inv(V)
 E=np.eye(K,dtype=np.int64);G=np.zeros((K,M),dtype=np.int64)
 G[:,:oc]=E[:,ordinary]@inv(Pc[:oc,:oc])%P
 end=oc;marks=[];runs=[]
 for cols,over in der:
  if over:
   end-=1;assert np.array_equal(G[:,end],E[:,cols[0]])
  else:runs.append([])
  G[:,end:end+len(cols)]=E[:,cols];runs[-1].extend(range(end+int(over),end+len(cols)))
  end+=len(cols);marks.append(end-1)
 assert end==cost and len(set(marks))==len(marks) and min(marks)>=u
 allmarks=marks+[k for k in range(1,M) if k not in marks][:d-len(marks)]
 W=Vi[:,allmarks];F=V[[k for k in range(M) if k not in allmarks]]
 assert rank(F)==M-d and not np.any(F@W%P) and not np.any(W.sum(axis=0)%P)
 v=L.ppow(t,u);DD=np.zeros((M,M),dtype=np.int64)
 vals=np.array([0]+[pow(i,P-2,P) for i in range(1,P)],dtype=np.int64)
 DD=(v[None,:]-v[:,None])*vals[(t[None,:]-t[:,None])%P]%P
 np.fill_diagonal(DD,u*L.ppow(t,u-1)%P)
 z=rng.integers(0,P,(p,ell),dtype=np.int64);zs=rng.integers(0,P,ell,dtype=np.int64)
 target=min(p*(d+1)+(d if aug else 0),K*ell)
 for ep in (7,11,19,37,71,83):
  G2=G.copy()
  for k,ee in enumerate(runs):G2[:,ee]=G2[:,ee]*pow(ep,len(runs)-k,P)%P
  Y=G2@V%P
  rows=np.concatenate((Y.T[:p,None,:],((Y[None,:,:]*DD[:p,None,:])@W%P).transpose(0,2,1)),axis=1)
  mat=np.einsum('ijk,il->ijkl',rows,z).reshape(p*(d+1),K*ell)%P
  if aug:
   D=Y@W%P
   mat=np.vstack((mat,np.einsum('ij,k->jik',D,zs).reshape(d,K*ell)%P))
  if rk(mat)==target:return sum(o for _,o in der),a//ell
 return False
