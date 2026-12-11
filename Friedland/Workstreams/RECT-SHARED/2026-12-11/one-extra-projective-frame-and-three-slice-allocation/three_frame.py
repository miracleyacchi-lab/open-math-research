"""Four fixed partial-arm templates for H2 and two exception controls."""
import numpy as np
from frame import tensor,rank
def build(b,kind,seed=0):
    rng=np.random.default_rng(2026121108+1009*b+101*kind+seed)
    A,B,C=[np.eye(k,dtype=np.int64) for k in (3,3,b)]
    F=[*A,np.ones(3,dtype=np.int64)];cols=[]
    for i,f in enumerate(F):
        if kind==0:
            cols.extend(tensor(a,f,C[i]) for a in A)
            cols.extend(tensor(f,y,C[i]) for y in B)
        cols.extend(tensor(f,f,z) for z in C)
    base=len(cols);D=5*b-16 if kind==0 else 5*b
    for _ in range((D+2)//3):
        y=rng.integers(1,1000,3,dtype=np.int64);z=rng.integers(1,1000,b,dtype=np.int64)
        cols.extend(tensor(a,y,z) for a in A)
    return np.array(cols,dtype=np.int64).T,base,D
if __name__=='__main__':
    for b,kind in [(3,1),(6,0),(7,0),(8,0),(4,0),(5,0)]:
        M,base,D=build(b,kind);es=sorted(set([0,D//3,(D+2)//3]))
        exp=[9*b-max(0,D-3*e,3*b-8-2*e if kind==0 else 0) for e in es]
        for p in (1009,1013):
            got=[rank(M[:,:base+3*e],p) for e in es];assert got==exp
            print(b,kind,p,es,got)
