from functools import lru_cache
import random

def bal(K,b):
 q,r=divmod(K,b);return [q]*(b-r)+[q+1]*r
def best(M,K,d,L,h):
 if K>=2*d:
  ms=bal(K,d);ds=[1]*d
 else:
  ms=bal(K,K-d);ds=[m-1 for m in ms]
 a=L-1;b=M+h
 cost=sum(max(0,a*m-b*e) for m,e in zip(ms,ds))
 return cost,ms,ds
@lru_cache(None)
def dp(K,d,a,b):
 if K==0:return 0 if d==0 else 10**9
 if K<2 or d<=0 or d>=K:return 10**9
 ans=10**9
 for m in range(2,K+1):
  for e in {1,m-1}:
   if e<=d:ans=min(ans,max(0,a*m-b*e)+dp(K-m,d-e,a,b))
 return ans
if __name__=='__main__':
 rng=random.Random(6502)
 for q in range(10000):
  K=rng.randint(4,32);d=rng.randint(1,K-2);M=rng.randint(K,K+d+3);L=rng.randint(1,M);h=rng.randint(0,L)
  v,_,_=best(M,K,d,L,h)
  z=dp(K,d,L-1,M+h)
  assert z==v,(M,K,d,L,h,z,v)
 print('PASS 10000 exact composition DP comparisons')
