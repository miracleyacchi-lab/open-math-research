"""G53D: equitable lanes + actual ordinary-relation cross transfer."""
from pathlib import Path
import sys,importlib.util,json
base=Path(__file__).resolve().parent
sys.path[:0]=[str(base/'../h3_g49'),str(base/'../h3_g41'),str(base/'../h3_g39')]
import poolcheck as L
np=L.np;P=L.P;ker=L.kernel;rank=L.rank
sp=importlib.util.spec_from_file_location('fast',base/'../h3_g50/fast_literal.py');fast=importlib.util.module_from_spec(sp);sp.loader.exec_module(fast)
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import lil_matrix
def setup(A,B,C):
 D=A+B-2;R=(A*B*C+D+C-1)//(D+C);E=A*B-R;m,q=divmod(R,A);n,r=divmod(R,C);T=n+bool(r)
 M=[m+1]*q+[m]*(A-q);K=[B-x for x in M];ts=[n+1]*r+[n]*(C-r)
 assert E<=n*D and A>=2*T and min(K)>=2*T-1
 return D,R,E,M,K,ts
def schedule(A,C,M,ts,seed):
 # MILP finds sample equitable proper colorings; exact integral validation follows.
 N=A*C;mat=lil_matrix((A+C+A*C,N),dtype=float);lo=[];hi=[]
 for h in range(A):
  mat[h,h*C:(h+1)*C]=1;lo.append(M[h]);hi.append(M[h])
 for l in range(C):
  mat[A+l,[h*C+l for h in range(A)]]=1;lo.append(ts[l]);hi.append(ts[l])
 for h in range(A):
  for l in range(C):
   mat[A+C+h*C+l,[h*C+l,h*C+(l+1)%C]]=1;lo.append(0);hi.append(1)
 rr=milp(np.random.default_rng(seed).random(N),integrality=np.ones(N),bounds=Bounds(np.zeros(N),np.ones(N)),constraints=LinearConstraint(mat.tocsr(),lo,hi),options={'time_limit':20})
 assert rr.x is not None
 x=np.rint(rr.x).astype(int).reshape(A,C);assert np.all((x==0)|(x==1)) and list(x.sum(1))==M and list(x.sum(0))==ts and np.all(x+np.roll(x,1,axis=1)<=1)
 return [[h for h in range(A) if x[h,l]] for l in range(C)],[(l+1)%C for l in range(C)]
def witness(A,B,C,seed):
 D,R,E,M,K,ts=setup(A,B,C)
 if A>=3*max(ts):H,succ=schedule(A,C,M,ts,seed)
 else:
  remaining=list(range(C));blocks=[]
  if C%2:
   spare=next((l for l in remaining if E<=ts[l]*(D-ts[l]+1)),None)
   if spare is not None:remaining.remove(spare);blocks.append([spare])
   else:
    cc=sorted(remaining,key=lambda l:ts[l])[:3];assert sum(ts[l] for l in cc)<=A
    blocks.append(cc);remaining=[l for l in remaining if l not in cc]
  blocks.extend(remaining[i:i+2] for i in range(0,len(remaining),2))
  H=[None]*C;succ=[None]*C;at=0
  for cc in blocks:
   assert sum(ts[l] for l in cc)<=A
   for j,l in enumerate(cc):
    H[l]=[(at+q)%A for q in range(ts[l])];at+=ts[l];succ[l]=cc[(j+1)%len(cc)]
  # Counts high group ordering can differ, but actual counts remain balanced.
  M=[sum(h in H[l] for l in range(C)) for h in range(A)];K=[B-m for m in M]
 pred=[succ.index(l) for l in range(C)]
 idx=[{} for _ in M];cnt=[0]*A
 for l,hh in enumerate(H):
  for h in hh:idx[h][l]=cnt[h];cnt[h]+=1
 assert cnt==M
 starts=np.cumsum([0]+K)
 rng=np.random.default_rng(seed)
 for tr in range(10):
  Y=[rng.integers(0,P,(B,m),dtype=np.int64) for m in M]
  Ps=[ker(y.T).T for y in Y]
  if any(p.shape[0]!=k for p,k in zip(Ps,K)):continue
  PY=[[p@y%P for y in Y] for p in Ps]
  V=[rng.integers(0,P,(M[h],A),dtype=np.int64) for h in range(A)]
  Z=np.zeros((A,max(M),C),dtype=np.int64)
  for l,hh in enumerate(H):
   for a,h in enumerate(hh):Z[h,idx[h][l],l]=1
  checks=[]
  for l,hh in enumerate(H):
   prev=pred[l];pp=H[prev] if prev!=l else [];rows=[]
   for h in hh:
    i=idx[h][l]
    for j in range(K[h]):
     x=np.zeros(E,dtype=np.int64);x[starts[h]+j]=1;rows.append(x)
    for g in range(A):
     if g in hh:continue
     x=np.zeros(E,dtype=np.int64);x[starts[g]:starts[g+1]]=PY[g][h][:,i];rows.append(x)
    for j in range(M[h]):
     if j==i:continue
     x=np.zeros(E,dtype=np.int64)
     for g in range(A):
      x[starts[g]:starts[g+1]]=(V[h][j,g]-V[h][i,g])*PY[g][h][:,j]%P
     rows.append(x)
   base_rank=rank(rows)
   assert len(rows)==len(hh)*(D-len(hh)+1)
   for g in pp:
    for aa,h in enumerate(pp):
     if g==h:continue
     x=np.zeros(E,dtype=np.int64);x[starts[g]:starts[g+1]]=PY[g][h][:,idx[h][prev]];rows.append(x)
   got=rank(rows);checks.append((base_rank,got))
   if got!=E:break
  else:
   # Literal owners from genuine x=e_h+lambda v_h and z=e_l+eps a_i e_next.
   owners=[]
   for l,hh in enumerate(H):
    for a,h in enumerate(hh):
     i=idx[h][l];z=np.zeros(C,dtype=np.int64);z[l]=1;z[succ[l]]=(z[succ[l]]+(a+1)*7)%P
     x=11*V[h][i]%P;x[h]=(x[h]+1)%P
     owners.append([x.tolist(),Y[h][:,i].tolist(),z.tolist()])
   return {'shape':[A,B,C],'owners':owners,'schedule':H,'successors':succ,'base_checks':checks,'seed':seed}
 raise AssertionError((A,B,C))
if __name__=='__main__':
 cases=[(6,9,14),(6,10,16),(6,13,22),(9,15,23),(9,16,25),(7,11,23),(10,14,25),(9,16,48),(12,21,32),(5,14,18),(6,12,19)]
 witnesses=[]
 for A,B,C in cases:
  w=witness(A,B,C,53000+A+B+C)
  print('normalized lane ranks',A,B,C,min(x[0] for x in w['base_checks']),min(x[1] for x in w['base_checks']),flush=True)
  witnesses.append(w)
 (base/'literal.json').write_text(json.dumps(witnesses,separators=(',',':')))
 for w in witnesses[:7]+witnesses[-2:]:fast.verify(w)
 print('PASS normalized',len(witnesses),'literal',9,flush=True)
