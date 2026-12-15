from pathlib import Path
import sys,json
from collections import Counter
from random import Random
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base))
from search import new_target,standard,choose
def scan(A,B,C,rng,trials=800):
 R,m,q=standard(A,B,C);K0=B-m
 if not q or R%B==0 or m<K0 or m+1>=B or m>=2*(K0-2)+1:return
 M=[m+1]*q+[m]*(A-q);K=[B-x for x in M]
 f0,f1,g=rng.sample(range(A),3)
 if any(M[h]<=K[g] or M[h]<=K[j] for h,j in [(f0,f1),(f1,f0)]):return
 def score(F,T):
  if any(M[h]<K[F[h]] or F[h]==h or T[h] in (h,F[h]) for h in range(A)):return 10**9
  return sum(new_target(M,K,i,F,T,C,R)[0] for i in range(A))
 def reset():
  F=[rng.choice([j for j in range(A) if j!=h]) for h in range(A)]
  T=[rng.choice([j for j in range(A) if j not in (h,F[h])]) for h in range(A)]
  F[f0]=f1;F[f1]=f0;T[f0]=T[f1]=g;return F,T
 F,T=reset();s=score(F,T);free=[i for i in range(A) if i not in (f0,f1)]
 for it in range(trials):
  if not s:
   detail=[new_target(M,K,i,F,T,C,R)[1] for i in range(A)]
   if detail[g] and detail[g][0]=='new':return M,F,T,detail
  if it%200==0 and it>0:F,T=reset();s=score(F,T)
  f=F[:];t=T[:];h=rng.choice(free)
  if rng.randrange(2):f[h]=rng.choice([j for j in range(A) if j not in (h,t[h])])
  else:t[h]=rng.choice([j for j in range(A) if j not in (h,f[h])])
  ss=score(f,t)
  if ss<=s or rng.random()<.02:F,T,s=f,t,ss
if __name__=='__main__':
 rng=Random(5183);co=Counter();found=[]
 for i in range(2400):
  A=rng.randrange(5,10);B=rng.randrange(A+1,35);C=rng.randrange(A+B-1,min((A-1)*(B-1),A+B+24))
  ret=scan(A,B,C,rng,500);co['sample']+=1
  if ret:
   co['genuine cycle graph']+=1
   if len(found)<10:
    found.append((A,B,C,ret));print(A,B,C,ret,flush=True)
 print(co,flush=True);(base/'cycle_graphs.json').write_text(json.dumps(found))
