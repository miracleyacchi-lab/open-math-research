from rational import *
rng=np.random.default_rng(6404)
for z in range(100):
 blocks=int(rng.integers(1,6));ms=rng.integers(2,6,size=blocks);ds=np.array([1 if rng.integers(2) else m-1 for m in ms]);K=sum(ms);d=sum(ds)
 if d>=K-1:continue
 M=int(rng.integers(K,K+d+3));L=int(rng.integers(1,M+1));h=int(rng.integers(L+1))
 a=np.zeros((blocks,L),dtype=int)
 for i,m in enumerate(ms):
  for _ in range(m):a[i,rng.integers(L)]+=1
 for _ in range(M-K):a[rng.integers(blocks),rng.integers(L)]+=1
 r=run(M,K,d,L,h,640400+z,(ms,a.sum(0),a,ds));print(M,K,d,L,h,*r,','.join(map(str,ds)),flush=True)
print('PASS',flush=True)
