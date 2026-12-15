"""Exact normalized rank tests for the multi-slot theorem. Not a universal proof."""
import numpy as np
from construct import rank
P=1009; rng=np.random.default_rng(6107)
n=0;hs=set();allgates=[]
for K in range(4,16):
 for d in range(1,K-1):
  for M in [K+d,K+d+2,2*K]:
   for ell in range(3,min(M,14)+1):
    for h in range(2,ell+1):
     m=M+h;s=m%ell
     if h>s or d*m>=K*ell:continue
     inc=[(-j*m)%ell for j in range(d)]
     if any(0<x<s and x>s-h for x in inc):continue
     allgates.append((K,d,M,ell,h))
print('gates',len(allgates),flush=True)
rng.shuffle(allgates)
for K,d,M,ell,h in allgates[:180]:
 ts=rng.choice(np.arange(P),M,replace=False);vs=rng.integers(P,size=M)
 W=rng.integers(P,size=(d,M));W[:,-1]=-W[:,:-1].sum(1)%P
 Y=rng.integers(P,size=(M,K));Z=rng.integers(P,size=(M,ell))
 A=[]
 for i in range(M):
  DD=np.array([(int(vs[j])-int(vs[i]))*pow((int(ts[j])-int(ts[i]))%P,-1,P)%P if j!=i else 0 for j in range(M)])
  R=np.vstack([Y[i],(W*DD)@Y%P])
  A.append((R[:,:,None]*Z[i][None,None,:]).reshape(d+1,-1)%P)
 extra=np.zeros((d,h,K,ell),dtype=np.int64);D=W@Y%P
 for j in range(h):extra[:,j,:,ell-h+j]=D
 rr=rank(np.concatenate(A+[extra.reshape(d*h,-1)]),P)
 expected=min(M*(d+1)+d*h,K*ell)
 assert rr==expected,(K,d,M,ell,h,rr,expected)
 n+=1;hs.add(h)
print('PASS',n,'extra dimensions',sorted(hs),flush=True)
