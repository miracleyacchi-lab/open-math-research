from merge import *
from collections import Counter
co=Counter()
for d in range(4,29):
 for K in range(d+2,61):
  M=K+d-1
  for ell in range(1,M):
   x=original_layout(M,K,d,ell)
   if x is None:continue
   b,a=x;pp=plan(M,b,a//ell)
   assert pp,(M,K,d,ell,b)
   co['narrow']+=1;co['narrow merged']+=sum(o for _,o in pp[1])>0
print('PASS narrow',co,flush=True)
rng=np.random.default_rng(52004)
for i in range(20000):
 K=int(rng.integers(3,500));d=int(rng.integers(1,K-1));M=int(rng.integers(K+2,K+d+4));p=int(rng.integers(1,M+1));ell=int(rng.integers(1,M+1))
 x=original_layout(M,K,d,ell,p)
 if x and x[1]//ell>=2:
  pp=plan(M,x[0],x[1]//ell);assert pp,(M,K,d,ell,p,x)
  co['wide subset q>=2']+=1;co['wide merged']+=sum(o for _,o in pp[1])>0
 x=A.layout(M,K,d)
 if x and (M+1)//x[0]>=2:
  pp=plan(M,x[1],(M+1)//x[0],True);assert pp,(M,K,d,x)
  co['aug q>=2']+=1;co['aug merged']+=sum(o for _,o in pp[1])>0
print('PASS',co,flush=True)
