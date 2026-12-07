import numpy as np
from scan import parameters,plan
from routing import route,profile,good
from verify import block,rank,null,marks

def run(d,m,p):
 s,r,h,K,W,e=parameters(d,m);z=route(d,m);assert z is not None
 h,K,W,e,c,T0,T1,rem=z;Ts=[T1]*K+[T0]*(s-K)
 if rem==1:
  j=next(i for i,T in enumerate(Ts) if good(h,e,W,K,c,T+1,int(i<K)));Ts[j]+=1;rem=0
 widths=[B for T in Ts for B in profile(T) if B>0]
 assert rem!=1 and all(good(h,e,W,K,c,T,int(i<K)) for i,T in enumerate(Ts))
 if rem>=2:widths += [2]*((rem-3)//2)+[3] if rem%2 else [2]*(rem//2)
 assert sum(widths)==W
 marked=marks(h,K);keep=np.array([i*h+j for i in range(h) for j in range(h) if (i,j) not in marked]);Q=len(keep);idx={v:i for i,v in enumerate(keep)}
 rng=np.random.default_rng(345678+m*100+d+p)
 for trial in range(5):
  amp=rng.integers(1,p,size=(s,K),dtype=np.int64);lam=rng.integers(2,p,size=(s,K),dtype=np.int64);used=[set() for _ in range(s)];pr=[[] for _ in range(s)];mi=[[] for _ in range(s)];retries=0
  for B in widths:
   P,M,z=block(d,h,K,B,p,rng,used,lam,keep,marked,amp);retries+=z
   for i in range(s):pr[i].append(P[i]);mi[i].append(M[i])
  kernels=[null(np.concatenate(pr[i]),p,2*Q) for i in range(s)];dims=[X.shape[1] for X in kernels];need=sum(dims)
  J=np.concatenate([np.concatenate(mi[i])@kernels[i]%p for i in range(s)],axis=1)
  C=np.zeros((2*K*(h-1),need),np.int64);row=0
  for l in range(K):
   for side in (0,1):
    for j in range(h):
     if j==l:continue
     ij=idx[j*h+l if side==0 else l*h+j];off=0
     for i,N in enumerate(kernels):
      C[row,off:off+N.shape[1]]=amp[i,l]*(N[ij]+lam[i,l]*N[Q+ij])%p;off+=N.shape[1]
     row+=1
  headrank=rank(J,p);totalrank=rank(np.concatenate([J,C]),p)
  print('ROUTE_ACTUAL',p,'a,m,r',2*s,m,r,'h,K',h,K,'pure_remaining',need,'head_rank',headrank,'all_rank',totalrank,'core_gain',totalrank-headrank,'retries',retries,'trial',trial,flush=True)
  if totalrank==need:return
 raise AssertionError('core routing rank')

if __name__=='__main__':
 for p in (1009,1013):
  for d,m in [(7,32),(7,34),(7,35),(7,37),(9,60),(10,73)]:
   assert plan(d,m) is None;run(d,m,p)
 print('ALL_ROUTING_ACTUAL_PASS',flush=True)
