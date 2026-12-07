"""Reduced extra-point width-two border, based on the preceding proven exact
Border(l,m,2,r,l) for represented first factors. General proof in PROOF.md.
Finite fields are exact checks, not the proof for arbitrary dimensions.
"""
import numpy as np, tempfile, subprocess
from pathlib import Path
from width_one import expected, ceildiv
from universal_border import construct
ROOT=Path(__file__).resolve().parent
P=101

def supported(l):return l>=4 and (l%2==0 or l>=7)

def bound(a,m,l):
    assert a>=l and supported(l) and m>=a
    v=l//4-1
    return ceildiv(l*(2*m-l+2),4)+(a-l)*(m-v)

def construct_case(a,m,l,seed):
    assert 4<=l<=a<=m and supported(l)
    rng=np.random.default_rng(seed)
    # Prior exact represented-slice border specialized with x in first l directions.
    X,Y,Z,XX,YY,ZZ=construct(l,m,100)
    assert len(X)==ceildiv(l*(2*m-l+2),4)
    # Perturb the old tails and heads by generic actual field values, keeping
    # represented factor choices fixed. The two full-rank conditions are open.
    # For each test the generic choice is checked by the literal full border.
    YY=rng.integers(P,size=(l,m+2),dtype=np.int64); ZZ=rng.integers(P,size=(l,m+2),dtype=np.int64)
    # Old points of represented slices are also generic, since using a random
    # head after keeping the interpolation witness may not retain full rank.
    # Nonempty-open intersection in characteristic zero is proved separately.
    X=rng.integers(P,size=(len(X),l),dtype=np.int64)
    Y=rng.integers(P,size=(len(X),m),dtype=np.int64);Z=rng.integers(P,size=(len(X),m),dtype=np.int64)
    X=np.pad(X,((0,0),(0,a-l)));XX=np.pad(np.eye(l,dtype=np.int64),((0,0),(0,a-l)))
    old=[(x,y,z) for x,y,z in zip(X,Y,Z)]
    v=l//4-1
    for i in range(l,a):
        for j in range(v,m):
            x=np.zeros(a,dtype=np.int64);x[i]=1
            y=np.zeros(m,dtype=np.int64);y[j]=1
            old.append((x,y,y.copy()))
    assert len(old)==bound(a,m,l)
    return old,list(zip(XX,YY,ZZ))

def literal(a,m,old,extra):
    b=m+2
    I,J,K=np.array([(i,j,k) for i in range(a) for j in range(b) for k in range(b) if j<2 or k<2]).T
    cols=[]
    for x,y,z in extra:
        for i in range(a):cols.append((I==i)*y[J]*z[K])
        for j in range(b):cols.append((J==j)*x[I]*z[K])
        for k in range(b):cols.append((K==k)*x[I]*y[J])
    for x,y,z in old:
        yp=np.r_[np.zeros(2,dtype=np.int64),y];zp=np.r_[np.zeros(2,dtype=np.int64),z]
        for j in range(2):cols.append((J==j)*x[I]*zp[K])
        for k in range(2):cols.append((K==k)*x[I]*yp[J])
    A=(np.array(cols,dtype=np.int64).T%P).astype('<u2').copy(order='C')
    with tempfile.NamedTemporaryFile() as f:
        A.tofile(f);f.flush();rr=int(subprocess.check_output([str(ROOT/'rank101'),str(A.shape[0]),str(A.shape[1]),f.name]))
    return A.shape,rr

def main():
    count=0
    cases=[(6,6,4),(7,9,4),(8,10,7),(9,9,8),(10,11,7),(11,11,8),(12,12,10),(13,13,12),(14,14,13),(15,17,14),(16,17,15),(20,20,19)]
    for a,m,l in cases:
        for seed in range(9182,9192):
            old,extra=construct_case(a,m,l,seed);shape,rank=literal(a,m,old,extra)
            if rank==shape[0]:break
            print('RETRY',a,m,l,seed,rank,shape,flush=True)
        assert rank==shape[0],(a,m,l,rank,shape)
        print('REDUCED_BORDER',a,m,l,len(old),shape,rank,'seed',seed,flush=True);count+=1
    print('ALL_REDUCED_BORDER_CASES',count,flush=True)
if __name__=='__main__':main()
