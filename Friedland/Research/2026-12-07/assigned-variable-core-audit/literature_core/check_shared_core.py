"""Literal shared-core rank experiments; these do not prove generic-rank formulas."""
import json
import numpy as np
from modular import rank

def core_matrix(p,h,k,P,prime,seed):
    rng=np.random.default_rng(seed)
    yy=rng.integers(1,prime,size=(k+P,h),dtype=np.int64)
    zz=rng.integers(1,prime,size=(k+P,h),dtype=np.int64)
    xx=rng.integers(1,prime,size=(k,p),dtype=np.int64)
    rad=(yy[:,:,None]*zz[:,None,:]%prime).reshape(k+P,h*h)
    rho=rank(rad,prime)
    rows=[]
    for i in range(p):
        for t in range(k+P):
            v=np.zeros((p,h,h),dtype=np.int64);v[i]=rad[t].reshape(h,h);rows.append(v.ravel())
    for t in range(k):
        for b in range(h):
            v=np.zeros((p,h,h),dtype=np.int64);v[:,b,:]=xx[t,:,None]*zz[t,None,:]%prime;rows.append(v.ravel())
        for c in range(h):
            v=np.zeros((p,h,h),dtype=np.int64);v[:,:,c]=xx[t,:,None]*yy[t,None,:]%prime;rows.append(v.ravel())
    total=rank(np.stack(rows),prime)
    return rho,total,total-p*rho

def main():
    prime=1009;count=0;fails=[]
    for h in range(2,9):
      for k in range(1,h+1):
       for p in range(1,min(k,6)+1):
        candidates=set([0,h*h-k, max(0,h*h-k-2*h+3),max(0,h*h-k-2*h+2),max(0,h*h-k-2*h+1)])
        for P in sorted(candidates):
          U=h*h-k-P
          target=min(U,k*(2*h-k-1)) if p==1 else min(p*U,k*U,2*k*(h-1))
          rho,total,M=core_matrix(p,h,k,P,prime,2026120700+count)
          count+=1
          if M!=target:
            alt=core_matrix(p,h,k,P,prime,2027120700+count)
            if alt[2]!=target:fails.append((p,h,k,P,U,M,alt[2],target))
    print('UNDERMARKED_TESTS',count,'COUNTEREXAMPLES',json.dumps(fails),flush=True)
    for prime in (1009,1013):
      for h in (3,5,7):
        k=(3*h-1)//2;P=0;p=3;rho,total,M=core_matrix(p,h,k,P,prime,2026120700+h+prime)
        U=h*h-k
        print('STRASSEN_CONTROL',prime,'p,h,k,P',[p,h,k,P],'radial',rho,'full_rank',total,'M',M,'naive',min(p*U,k*U,2*k*(h-1)),'theorem',3*U-1,flush=True)
        assert total==3*h*h-1 and M==3*U-1
    assert not fails

if __name__=='__main__':main()
