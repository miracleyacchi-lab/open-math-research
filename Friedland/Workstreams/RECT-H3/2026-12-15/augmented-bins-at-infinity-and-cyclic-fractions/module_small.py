from module_check import check,np,Counter
rng=np.random.default_rng(5166); co=Counter()
for M in range(4,19):
 for K in range(3,M):
  for d in range(1,K-1):
   a=check(M,K,d,rng)
   if a is None:continue
   delta,d,v=a;co['pass']+=1;co['tail']+=delta>d;co['short']+=delta<d;co['exact']+=delta==d
   co['v0']+=v==0;co['v1']+=v==1
print('PASS',co,flush=True)
