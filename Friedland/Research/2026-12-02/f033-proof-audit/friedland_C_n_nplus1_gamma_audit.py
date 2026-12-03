#!/usr/bin/env python3
"""Independent modular verification of exact gamma scaling det K(gamma).
For all n it is an algebraic identity K(gamma)=K(ones) diag(gamma_0 I2,...).
These finite mod-p checks detect implementation mistakes, not a general proof.
"""
import sys, numpy as np
from friedland_C_n_nplus1_residual import residual

def detmod(A,p):
 B=A.copy()%p
 n=B.shape[0];sign=1;acc=1
 for j in range(n):
  k=next((k for k in range(j,n) if B[k,j]),None)
  if k is None:return 0
  if k!=j:B[[j,k],:]=B[[k,j],:];sign=-sign
  u=int(B[j,j]);acc=acc*u%p;inv=pow(u,-1,p)
  for i in range(j+1,n):
   m=int(B[i,j])*inv%p
   if m:B[i,j:]=(B[i,j:]-m*B[j,j:])%p
 return sign*acc%p

def verify(n,p=1009):
 rank,K,_=residual(n,p,False)
 d0=detmod(K,p)
 assert (rank==2*n)==(d0!=0)
 gamma=np.array([1+i for i in range(n)],dtype=np.int64)
 Kg=K.copy()
 for i,v in enumerate(gamma):Kg[:,2*i:2*i+2]=Kg[:,2*i:2*i+2]*v%p
 d1=detmod(Kg,p)
 factor=1
 for v in gamma:factor=factor*int(v)**2%p
 assert d1==d0*factor%p
 print(f'GAMMA_SCALING_VERIFIED n={n} p={p} detK={d0} detKgamma={d1} ratio={factor} rank={rank}')

if __name__=='__main__':
 for n in list(map(int,sys.argv[1:])) or list(range(3,18)):
  verify(n,1009)
