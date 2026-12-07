"""Search and replay finite unrepresented slice cores for the width-two border.
q slices, two head coordinates, d old coordinates, l0=4+s extra evaluations
per slice and r old rank-one factor pairs with four actual arms each.
"""
import numpy as np
from width_one import rank_mod,ceildiv

def matrix(q,d,s,p,seed):
    rng=np.random.default_rng(seed)
    l0=4+s;r=ceildiv(q*(4*d-s),4);b=d+2
    I,J,K=np.array([(i,j,k) for i in range(q) for j in range(b) for k in range(b) if j<2 or k<2]).T
    Y=rng.integers(p,size=(l0,b),dtype=np.int64); Z=rng.integers(p,size=(l0,b),dtype=np.int64)
    Xo=rng.integers(p,size=(r,q),dtype=np.int64);Yo=rng.integers(p,size=(r,d),dtype=np.int64);Zo=rng.integers(p,size=(r,d),dtype=np.int64)
    cols=[]
    for y,z in zip(Y,Z):
        for i in range(q):cols.append((I==i)*y[J]*z[K])
    for x,y,z in zip(Xo,Yo,Zo):
        yp=np.r_[np.zeros(2,dtype=np.int64),y];zp=np.r_[np.zeros(2,dtype=np.int64),z]
        for j in range(2):cols.append((J==j)*x[I]*zp[K])
        for k in range(2):cols.append((K==k)*x[I]*yp[J])
    A=np.array(cols).T%p
    return A,(Y,Z,Xo,Yo,Zo)

def main():
    for d in (2,3,4):
        for s in (1,2,3):
            for q in range(1,5):
                for seed in range(100,110):
                    A,_=matrix(q,d,s,101,seed);r=rank_mod(A,101)
                    if r==A.shape[0]:break
                print('CORE',q,d,s,A.shape,'rank',r,'seed',seed,'success',r==A.shape[0],flush=True)
if __name__=='__main__':main()
