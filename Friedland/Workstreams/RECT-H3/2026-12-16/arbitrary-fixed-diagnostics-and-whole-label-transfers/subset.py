from check import *
rng=np.random.default_rng(68003);cnt=Counter()
for j in range(80):
 d=int(rng.integers(2,6));K=int(rng.integers(d+2,27))
 if j%2==0:K=max(K,8 if d==2 else (11 if d==3 else d*d))
 M=K+int(rng.integers(0,3));p=int(rng.integers(0,M+1));L=int(rng.integers(1,M+5))
 if j%2==0:Amax=K-(8 if d==2 else (11 if d==3 else d*d))
 else:Amax=K
 a=list(map(int,rng.integers(0,Amax+1,size=L)));h=list(map(int,rng.integers(0,d+1,size=L)))
 z=trial(M,K,d,a,h,68300+j,p_eval=p)
 cnt['cases']+=1;cnt['strict_subset']+=p<M;cnt['L_gt_M']+=L>M;cnt['full_bound']+=z[1]==z[2]
 print(j,M,K,d,p,L,a,h,z,flush=True)
print('PASS',dict(cnt))
