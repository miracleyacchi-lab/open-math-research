"""Replay the 107 diagonal stacks via the pre-existing smaller slice algorithm."""
from pathlib import Path
import hashlib
import importlib.util
import numpy as np
from verify107 import cases,P

def reduction():
    root = Path(__file__).resolve().parent
    f = root.parent/'first-factor-slice-elimination/verify.py'
    if not f.exists():
        f = root/'slice_source.py'
    if hashlib.sha256(f.read_bytes()).hexdigest() != "dc458f78c4ce73596af9eaf84fb979b3e4c091b79846313d37afb18d667f63bd":
        raise ValueError('slice verifier changed')
    spec=importlib.util.spec_from_file_location('slice_source',f)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

def verify(c,red):
    a,m,h,q,k,d,N,L=[c[t] for t in ('a','m','h','q','k','d','N','templates')]
    assert m==2*q+h and a*q+k==(a*m*m+a+2*m-3)//(a+2*m-2)
    assert 0<=k<=a and q*d-N==(a*q+k)*(a+2*m-2)-a*m*m
    assert max(N,a,h*h,2*h+1,4*k)*P**3 < 2**61
    gen=red.RNG(c['seed'])
    Y=gen.draw(k*h).reshape(k,h)
    Z=gen.draw(k*h).reshape(k,h)
    I=np.eye(h,dtype=np.int64)
    mark=np.einsum('ti,tj->tij',Y,Z).reshape(k,h*h)%P
    K=[]
    for i in range(a):
        A=mark
        if i<k:
            A=np.vstack((A,np.kron(I,Z[i]),np.kron(Y[i],I)))
        T=red.null(A,h*h)
        assert T.shape[1]==h*h-k-(2*h-2 if i<k else 0)
        K.append(T)
    sizes=[x.shape[1] for x in K]
    assert sum(sizes)==N
    pool=[]
    for j in range(L):
        f=gen.draw(a*(a+2*h+4)).reshape(a,-1)
        S,E=red.template(f,Y,Z,K)
        assert E==a*max(0,2*h+2-a) and E<=4*k
        assert S.shape==(d,N)
        pool.append(S)
    w=1+red.RNG(c['scale']).draw(q*a).reshape(q,a)%1008
    # Eliminate columns from the right. The old checker starts on the left.
    M=np.vstack([pool[i%L]*np.repeat(w[i],sizes)%P for i in range(q)])
    _,pv=red.rref(M[:,::-1],N)
    assert len(pv)==N
    return 4*a*(h+1),2*h+1,E,N

if __name__=='__main__':
    if not __debug__: raise ValueError('assertions required')
    red=reduction()
    assert red.P==P and all(P%i for i in range(2,32))
    totals=[]
    for i,c in enumerate(cases()):
        B,b,e,n=verify(c,red)
        totals.append((B,b,e,n))
        print('PASS',i,c['a'],c['m'],B,b,e,n,flush=True)
    print('ALL_OK',len(totals),'maxima',*map(max,zip(*totals)),'columns',sum(t[3] for t in totals))
