"""Reconstruct the three selected integer minors directly from the Lean
input arrays and check both inverse products in F_1009. External audit only."""
from pathlib import Path
import hashlib,re
import numpy as np
from gram import checked,mul,P
def verify(d,g):
    p=Path(__file__).resolve().parents[1]/'combined'/('Grid%d.lean'%d)
    text=p.read_text()
    def array(name):
        t=re.search('def '+name+r' : Array [^\n]*? := #\[(.*?)\]',text,re.S)
        if not t:raise ValueError(name)
        return np.array([int(x) for x in t.group(1).split(',')],dtype=np.int64)
    a=d+2
    n=a*d*d
    assert n+2==a+2*g*d
    xr,xc=[array(k+'Data').reshape(g,a)%P for k in ('xr','xc')]
    y,z=[array(k+'Data').reshape(g,d)%P for k in ('y','z')]
    assert np.array_equal(xr[0],xc[0])
    selected,order,back=map(array,('selected','rowOrder','rowInverse'))
    assert len(selected)==len(set(selected))==len(order)==len(back)==n
    assert np.all((0<=selected)&(selected<n+2))
    assert np.array_equal(order[back],np.arange(n)) and np.array_equal(back[order],np.arange(n))
    i,j,k=np.unravel_index(order,(a,d,d))
    M=np.zeros((n,n),dtype=np.int64)
    for t,c in enumerate(selected):
        if c<a:
            M[:,t]=(i==c)*y[0,j]*z[0,k]
        elif c<a+g*d:
            h,r=divmod(int(c)-a,d)
            M[:,t]=(j==r)*xc[h,i]*z[h,k]
        else:
            h,r=divmod(int(c)-a-g*d,d)
            M[:,t]=(k==r)*xr[h,i]*y[h,j]
    # Every dot product is an integer < 2^53 throughout modular elimination.
    assert n*(P-1)**2<2**52 and n<=2048
    M=(M%P).astype(float)
    X=checked(M)
    assert np.array_equal(mul(X,M),np.eye(n))
    def sha(arr):return hashlib.sha256(arr.astype('<u2').tobytes()).hexdigest()
    print('OK',a,d*g,'size',n,'nonzero',np.count_nonzero(M),'matrix',sha(M),'inverse',sha(X),flush=True)
    return X.astype(np.uint16)
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    for d,g in ((7,31),(9,49),(11,71)):verify(d,g)
