"""Replay the deterministic five-slice template factors (no global-width extrapolation)."""
import numpy as np
from modrank import rank
D=5
N=6
PRIMES=(1009,1013)
def tensor(x,y,z):return np.einsum('i,j,k->ijk',x,y,z).ravel()
def make(kind,f,g,seed):
    rng=np.random.default_rng(2026121107+1000003*(N-6)+10007*f+101*g+1234567*kind+seed)
    if kind==0:a,b=N+f,N+g
    else:a,b=N,D
    AA,BB,CC=[np.eye(k,dtype=np.int64) for k in (D,a,b)]
    x=rng.integers(1,1000,(N,D),dtype=np.int64);cols=[]
    if kind==0:
        for i in range(N):
            cols.extend(tensor(xx,BB[i],CC[i]) for xx in AA)
            cols.extend(tensor(x[i],yy,CC[i]) for yy in BB)
            cols.extend(tensor(x[i],BB[i],zz) for zz in CC)
        defect=D*a*b-N*(D+a+b-2)
    else:
        for i in range(N):cols.extend(tensor(x[i],BB[i],zz) for zz in CC)
        defect=(D-1)*a*b
    base=len(cols);E=(defect+D-1)//D
    for _ in range(E):
        y=rng.integers(1,1000,a,dtype=np.int64);z=rng.integers(1,1000,b,dtype=np.int64)
        cols.extend(tensor(xx,y,z) for xx in AA)
    return np.array(cols,dtype=np.int64).T,base,defect
if __name__=='__main__':
    count=0
    for N in range(6,10):
        for kind,f,g in [(0,f,g) for f in range(5) for g in range(5)]+[(1,0,0)]:
            M,base,defect=make(kind,f,g,0);exp=M.shape[0]-defect
            es=sorted(set((0,defect//D,(defect+D-1)//D)))
            expected=[exp+min(D*e,defect) for e in es]
            for p in PRIMES:
                got=[rank(M[:,:base+D*e],p) for e in es]
                assert got==expected,(N,kind,f,g,p,got,expected)
                print(N,kind,f,g,p,got);count+=1
    print('profile-prime certificates',count)
