from check import *
rng=np.random.default_rng(6310);pool=[]
for K in range(4,15):
 for d in range(1,K-1):
  for M in range(K+1,min(K+d+1,20)):
   for L in range(1,M+1):
    for h in range(L+1):
     if setup(M,K,d,L,h) is not None:continue
     cfg=setup(M,K,d,L,h,partial=True)
     lengths,R,dest,free,surplus,goal,upper=cfg
     if goal<=K*L-sum(free):continue
     pool.append((M,K,d,L,h))
rng.shuffle(pool);counts=Counter()
for k,item in enumerate(pool[:100]):
 M,K,d,L,h=item
 r=run(*item,6310000+k,partial=True)
 tags=['all','partial-anchor','transfer']
 if r[2]==r[3]:tags.append('expected rank')
 else:tags.append('lower bound only')
 if h>1:tags.append('multislot')
 counts.update(tags)
 print(*item,*r,','.join(tags),flush=True)
print('PASS',dict(counts),'pool',len(pool),flush=True)
