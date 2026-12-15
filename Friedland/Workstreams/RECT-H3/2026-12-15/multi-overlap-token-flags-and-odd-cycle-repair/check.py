from merge import *
from collections import Counter
rng=np.random.default_rng(52212);co=Counter()
for i in range(12000):
 K=int(rng.integers(5,32));d=int(rng.integers(2,K-1))
 mode=i%4
 if mode==0:M=K+d-1;p=M;ell=int(rng.integers(1,M))
 elif mode==1:M=K+int(rng.integers(2,max(3,d)));p=M;ell=int(rng.integers(1,M))
 elif mode==2:M=K+int(rng.integers(2,max(3,d)));p=int(rng.integers(2,M+1));ell=int(rng.integers(1,p))
 else:M=K+int(rng.integers(2,max(3,d)));p=M;ell=1
 aug=mode==3
 xx=A.layout(M,K,d) if aug else original_layout(M,K,d,ell,p)
 if xx is None:continue
 if aug:ell,b,delta=xx;a=M+1
 else:b,a=xx
 pp=plan(M,b,a//ell,aug)
 if pp is None:continue
 merges=sum(o for _,o in pp[1])
 if merges==0:continue
 if co['total']>=400:break
 for j in range(4):
  t=test(M,K,d,ell,p,aug,rng)
  if t:break
 assert t,(M,K,d,ell,p,aug,pp)
 co['total']+=1;co['augmented']+=aug;co['subset']+=p<M;co['original']+=not aug;co['narrow']+=M==K+d-1;co['q1']+=a//ell==1;co['multi']+=merges>=2;co['max merge']=max(co['max merge'],merges);co['retries']+=j
 if co['total']%50==0:print(co,flush=True)
print('PASS',co,flush=True)
