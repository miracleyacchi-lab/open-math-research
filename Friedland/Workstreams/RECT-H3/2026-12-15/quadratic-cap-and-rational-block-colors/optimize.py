from functools import lru_cache
import random
@lru_cache(None)
def parts(K,j,m=1):
 if j==0:return ((),) if K==0 else ()
 if K<j*m:return ()
 return tuple((v,)+p for v in range(m,K//j+1) for p in parts(K-v,j-1,v))
def bal(K,j):
 if j==0:
  assert K==0;return ()
 q,r=divmod(K,j);return (q,)*(j-r)+(q+1,)*r
def bound(M,K,d,L,h,lens):
 tau=M-K
 rs=[max(0,M+h-m*(M-L+h)) for m in lens]
 aa=[max(0,r-m) for r,m in zip(rs,lens)]
 A=sum(aa);B=sum(max(0,m-r) for r,m in zip(rs,lens));C=sum(sorted((max(0,x-1) for x in aa),reverse=True)[:tau])
 return max(0,max(0,A-tau)-min(B,C))
def optimized(M,K,d,L,h):
 j=K-d;t=min(M-K,j)
 if t==0 or t==j:return bound(M,K,d,L,h,bal(K,j)),bal(K,j)
 out=[]
 for v in range(t,K-(j-t)+1):
  a=bal(v,t);b=bal(K-v,j-t)
  if a[-1]>b[0]:continue
  out.append((bound(M,K,d,L,h,a+b),a+b))
 return min(out)
if __name__=='__main__':
 rng=random.Random(6405);dif=0
 for z in range(10000):
  K=rng.randint(4,32);d=rng.randint(1,K-2);M=rng.randint(K,K+d+2);L=rng.randint(1,M);h=rng.randint(0,L);j=K-d
  out=min(bound(M,K,d,L,h,p) for p in parts(K,j));opt,p=optimized(M,K,d,L,h)
  assert out==opt,(M,K,d,L,h,out,opt,p)
  if opt<bound(M,K,d,L,h,bal(K,j)):dif+=1
 print('PASS 10000 partition optimizations; strict improvements over balanced:',dif)
