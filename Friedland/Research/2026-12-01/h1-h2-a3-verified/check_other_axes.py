#!/usr/bin/env python3
"""Additional finite tests for OTHER first axes in PR #169348 H2.
Exact GF(101) tangent rank; not a proof of the infinite H2 or genericity.
"""
from math import ceil
import hashlib, json, time
import numpy as np
from check_tangent import rank_mod_numba, rank_mod_row
P=101

def value(a,m,t,c,i):
    key=f'friedland-other-20261201/{a}/{m}/{t}/{c}/{i}'.encode()
    return 1+int.from_bytes(hashlib.sha256(key).digest()[:8],'big')%(P-1)

def run(a,m):
    assert a>=3 and a<=m and m<(a-1)*(m-1) and a not in (5,6,7)
    assert not (a==3 and m%2==1), (a,m)
    r=ceil(a*m*m/(a+2*m-2));D=2*a*m*m+1
    x=np.fromiter((value(a,m,t,'x',i) for t in range(r) for i in range(a)),dtype=np.int64).reshape(r,a)
    y=np.fromiter((value(a,m,t,'y',i) for t in range(r) for i in range(m)),dtype=np.int64).reshape(r,m)
    z=np.fromiter((value(a,m,t,'z',i) for t in range(r) for i in range(m)),dtype=np.int64).reshape(r,m)
    M=np.zeros((a*m*m,r*(a+2*m)),dtype=np.int64)
    for t in range(r):
        offset=t*(a+2*m)
        for i in range(a):
            M[i*m*m:(i+1)*m*m,offset+i]=(y[t,:,None]*z[t,None,:]).reshape(-1)%P
        for j in range(m):
            for i in range(a):
                st=i*m*m+j*m
                M[st:st+m,offset+a+j]=x[t,i]*z[t]%P
        for k in range(m):
            for i in range(a):
                st=i*m*m+k
                M[st:st+m*m:m,offset+a+m+k]=x[t,i]*y[t]%P
    # full formula audit for every nonzero row/column type
    for t in range(r):
        o=t*(a+2*m)
        for i in range(a):
            for j in range(m):
                for k in range(m):
                    row=i*m*m+j*m+k
                    assert M[row,o+i]==y[t,j]*z[t,k]%P
                    assert M[row,o+a+j]==x[t,i]*z[t,k]%P
                    assert M[row,o+a+m+k]==x[t,i]*y[t,j]%P
    s=time.monotonic()
    rk=rank_mod_numba(M.copy(),P)
    rk2=rank_mod_row(M,P) if a*m*m<800 else None
    assert rk2 is None or rk2==rk
    return {'a':a,'m':m,'r':r,'D':D,'rows':a*m*m,'cols':M.shape[1],'rank_mod101':int(rk),'full':rk==a*m*m,'independent_rank':rk2,'seconds':round(time.monotonic()-s,3),'sha256':hashlib.sha256(x.astype('<u2').tobytes()+y.astype('<u2').tobytes()+z.astype('<u2').tobytes()).hexdigest()}

if __name__=='__main__':
    cases=[(3,4),(3,6),(3,8),(4,4),(4,5),(4,6),(4,8),(8,8),(8,9),(8,10),(9,9),(9,10),(10,10),(11,11),(12,12)]
    for a,m in cases:
        x=run(a,m)
        print(json.dumps(x,sort_keys=True),flush=True)
        if not x['full']: raise SystemExit('NOT_FULL: '+str((a,m)))
    print('EXACT_OTHER_AXIS_CERTIFICATES_VERIFIED',len(cases),flush=True)
