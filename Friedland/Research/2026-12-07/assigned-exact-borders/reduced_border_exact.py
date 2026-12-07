"""Exact minimum width-two border with the shared last old point.
Proof uses the prefix and residual Grassmann dominance witnesses.
"""
import numpy as np
from width_one import ceildiv
from reduced_border import literal,P
from reduced_border_strong import construct as separate

def rmin(a,m,l):return ceildiv(a*(4*m+4)-l*(a+2*m+2),4)

def construct(a,m,l,seed):
    q=a-l;A=l*(2*m-l+2);B=q*(4*m+4-l)
    if ceildiv(A,4)+ceildiv(B,4)==ceildiv(A+B,4):return separate(a,m,l,seed)
    assert l%2 and q%4 and A%4+B%4<=4 and A%4 and B%4
    rng=np.random.default_rng(seed)
    l0=4+l%4;v=(l-l0)//4;s=l%4;d0=3
    assert m>=v+d0
    XX=np.pad(np.eye(l,dtype=np.int64),((0,0),(0,q)))
    YY=rng.integers(P,size=(l,m+2),dtype=np.int64);ZZ=rng.integers(P,size=(l,m+2),dtype=np.int64)
    old=[]
    for _ in range(A//4):
        x=np.r_[rng.integers(P,size=l),np.zeros(q,dtype=np.int64)]
        old.append((x,rng.integers(P,size=m,dtype=np.int64),rng.integers(P,size=m,dtype=np.int64)))
    for i in range(l,a):
        for j in range(v+d0,m):
            x=np.zeros(a,dtype=np.int64);x[i]=1;y=np.zeros(m,dtype=np.int64);y[j]=1;old.append((x,y,y.copy()))
    last=l+4*(q//4)
    for i in range(l,a,4):
        n=min(4,a-i);r0=n*(4*d0-s)//4
        for _ in range(r0):
            x=np.zeros(a,dtype=np.int64);x[i:i+n]=rng.integers(P,size=n)
            y=np.zeros(m,dtype=np.int64);z=y.copy();y[v:v+d0]=rng.integers(P,size=d0);z[v:v+d0]=rng.integers(P,size=d0)
            old.append((x,y,z))
    x=np.zeros(a,dtype=np.int64);x[:l]=rng.integers(P,size=l);x[last:]=rng.integers(P,size=a-last)
    old.append((x,rng.integers(P,size=m,dtype=np.int64),rng.integers(P,size=m,dtype=np.int64)))
    assert len(old)==rmin(a,m,l)
    return old,list(zip(XX,YY,ZZ))

def main():
    cases=[(6,6,5),(7,8,5),(8,8,5),(8,9,5),(8,8,7),(8,9,7),(9,10,7),(10,10,7),(13,14,9),(16,16,9),(18,18,15),(20,20,17),(14,16,13),(16,20,15)]
    total=0
    for a,m,l in cases:
        A=l*(2*m-l+2);B=(a-l)*(4*m+4-l)
        if ceildiv(A,4)+ceildiv(B,4)==rmin(a,m,l):continue
        for seed in range(9121,9141):
            old,extra=construct(a,m,l,seed);shape,rr=literal(a,m,old,extra)
            if rr==shape[0]:break
            print('RETRY',a,m,l,seed,rr,shape,flush=True)
        assert rr==shape[0],(a,m,l,rr,shape)
        print('EXACT_SHARED_BORDER',a,m,l,'remainders',A%4,B%4,'r',len(old),shape,rr,'seed',seed,flush=True);total+=1
    print('ALL_EXACT_SHARED_CASES',total,flush=True)
if __name__=='__main__':main()
