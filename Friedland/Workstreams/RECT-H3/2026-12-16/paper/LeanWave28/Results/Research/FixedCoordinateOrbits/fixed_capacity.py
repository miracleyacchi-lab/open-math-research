"""Heuristic capacity search, exact verification on any positive hit.
One/two fixed coordinate labels, common C_K orbit weight space.
A capacity hit does not prove a full rank, even numerically.
"""
import itertools, json, math, sys
import numpy as np
def search(a,b,c):
 N=a*b*c;L=a+b+c-2;R=(N+L-1)//L;sig=R*L-N
 for f in (1,2):
  for K in sorted((k for k in range(11,180) if (R-f)%k==0 and (R-f)//k>=3),reverse=True):
   if sig>2:continue
   X=np.bincount(np.arange(a)%K,minlength=K).astype(np.int64);xa=1 if f==2 else 0
   n=(R-f)//K; nL=n*L
   B=[];i,j=np.triu_indices(K)
   tt=np.arange(K)
   for z in (a, -a, 1, -1, c, -c, a*c, -a*c, *range(2,min(K,60))):
    z%=K
    if math.gcd(z,K)==1 and z not in B:B.append(z)
   for step in B:
    Y=np.bincount(step*np.arange(b)%K,minlength=K).astype(np.int64)
    ya=step if f==2 else 0
    kern=np.zeros(K,dtype=np.int64)
    for h in range(K):kern+=int(X[h])*np.roll(Y,h)
    kern[0]-=1
    if f==2:kern[(xa+ya)%K]-=1
    ev=np.fft.fft(kern)
    if min(abs(ev))<1e-10:continue
    inv=np.fft.ifft(1/ev).real
    shifts=inv[(tt[None,:]-tt[:,None])%K]
    deffirst=(
      np.zeros((1,min(K,8))) if sig==0 else
      shifts[:, :8] if sig==1 else shifts[i,:8]+shifts[j,:8])
    for za in (range(K) if f==2 else (0,)):
     rhs=np.full(K,nL,dtype=np.int64)+X+Y
     rhs[0]-=2
     if f==2:
      rhs+=np.roll(X,ya+za)+np.roll(Y,xa+za)
      rhs[(xa+ya+za)%K]-=2
     base=np.fft.ifft(np.fft.fft(rhs)/ev).real
     cand=base[:deffirst.shape[1]]-deffirst
     ks=np.nonzero(np.max(np.abs(cand-np.rint(cand)),axis=1)<1e-6)[0]
     for k in ks:
      ds=[] if sig==0 else [k] if sig==1 else [i[k],j[k]]
      z=base.copy()
      for d in ds:z-=shifts[d]
      Z=np.rint(z).astype(np.int64)
      if np.max(np.abs(z-Z))>1e-6 or np.min(Z)<0 or np.sum(Z)!=c:continue
      if Z[0]<=0 or (f==2 and (Z[za]<=0 or (za==0 and Z[0]<2))):continue
      actual=np.zeros(K,dtype=np.int64)
      for h in range(K):actual+=int(Z[h])*np.roll(kern,h)
      target=rhs.copy()
      for d in ds:target[d]-=1
      if np.array_equal(actual,target):
       print(json.dumps(dict(a=a,b=b,c=c,R=R,f=f,K=K,n=n,two_anchors=[(0,0,0)]+([(int(xa),int(ya),int(za))] if f==2 else []),xstep=1,ystep=step,z_multiplicities=Z.tolist(),deficient=[int(d) for d in ds])),flush=True)
       break
     else:continue
     break
    else:continue
    break
for s in sys.argv[1:]:
 search(*(int(x) for x in s.split('-')))
