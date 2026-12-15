import sys,json
from pathlib import Path
from random import Random
from collections import Counter
base=Path(__file__).resolve().parent;sys.path[:0]=[str(base/'../h3_g50'),str(base/'../h3_g49'),str(base)]
# import G50 search by path, not this script
import importlib.util
sp=importlib.util.spec_from_file_location('g50_search',base/'../h3_g50/search.py');old=importlib.util.module_from_spec(sp);sp.loader.exec_module(old)
from gate import standard,choose
from augmented import layout

def new_target(M,K,g,F,T,C,R):
 old_gap,old_info=old.target(M,K,g,F,T,C,R)
 if old_gap==0:return 0,('old',old_info)
 S=[h for h,f in enumerate(F) if f==g];H=[h for h,t in enumerate(T) if t==g and M[h]>K[F[h]]]
 ell=C-M[g]-sum(M[h] for h in S);N=R-M[g]-sum(M[h] for h in S);k=K[g]
 cap=[];priv=[]
 if not H:return old_gap,None
 for h in H:
  m=M[h];d=m-K[F[h]];n=min(d+1,k);c=m*n;lam,r=divmod(c,k)
  if m<k:return old_gap,None
  if lam and old.rho(m,k,d,m,min(lam,ell))!=k*min(lam,ell):return old_gap,None
  if r:
   if old.rho(m,k,d,m,lam+1)!=c:return old_gap,None
   x=layout(m,k,d)
   if x is None or sum(map(len,x[1]))>m:return old_gap,None
  cap.append(c);priv.append(lam)
 gap=max(0,k*ell-min(sum(cap),k*ell)-(N-sum(M[h] for h in H)))
 if gap<old_gap:return gap,('new',ell,N,H,cap,priv,old_gap)
 return old_gap,None
def scan(A,B,C,rng,trials=800):
 R,m,q=standard(A,B,C);K0=B-m
 if not q or R%B==0 or m<K0 or m+1>=B or m>=2*(K0-2)+1:return
 M=[m+1]*q+[m]*(A-q);K=[B-x for x in M]
 def score(F,T):
  if any(M[h]<K[F[h]] or F[h]==h or T[h] in (h,F[h]) for h in range(A)):return 10**9
  return sum(new_target(M,K,g,F,T,C,R)[0] for g in range(A))
 F=[(h+1)%A for h in range(A)];T=[(h+2)%A for h in range(A)];s=score(F,T)
 for it in range(trials):
  if not s:
   detail=[new_target(M,K,g,F,T,C,R)[1] for g in range(A)]
   if any(x and x[0]=='new' for x in detail):return M,F,T,detail
  if it%200==0 and it>0:
   F=[rng.choice([j for j in range(A) if j!=h]) for h in range(A)]
   T=[rng.choice([j for j in range(A) if j not in (h,F[h])]) for h in range(A)];s=score(F,T)
  f=F[:];t=T[:];h=rng.randrange(A)
  if rng.randrange(2):f[h]=rng.choice([j for j in range(A) if j not in (h,t[h])])
  else:t[h]=rng.choice([j for j in range(A) if j not in (h,f[h])])
  ss=score(f,t)
  if ss<=s or rng.random()<.02:F,T,s=f,t,ss
if __name__=='__main__':
 rng=Random(5177);co=Counter();found=[]
 for i in range(1800):
  A=rng.randrange(5,10);B=rng.randrange(A+1,39);C=rng.randrange(A+B-1,min((A-1)*(B-1),A+B+30))
  ret=scan(A,B,C,rng,700);co['sample']+=1
  if ret:
   co['new graph']+=1
   if not choose(A,B,C) and not choose(B,A,C):
    co['outside three tested circular patterns']+=1
    if len(found)<10:
     found.append((A,B,C,ret));print(A,B,C,ret,flush=True)
 print(co,flush=True);(base/'graphs.json').write_text(json.dumps(found))
