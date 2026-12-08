import numpy as np
from verify import coeff, rank

for p in [1009,1013]:
    e=np.eye(2,dtype=np.int64)
    P=[np.kron(x[:,None],e) for x in e]
    Q=[np.kron(e,x[:,None]) for x in e]
    T=coeff([P,Q],[1,1],p)
    r=rank(T,p)
    assert T.shape==(16,8) and r==7
    print(p,T.shape,r)
