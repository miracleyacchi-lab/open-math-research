"""Literal verification of strong reduced width-two border.
General result uses twelve fixed q<=4, d=2 residual cores, not finite extrapolation.
"""
import numpy as np
from width_one import ceildiv,expected
from reduced_border import literal,P

def bound(a,m,l):
    q=a-l
    return ceildiv(l*(2*m-l+2),4)+ceildiv(q*(4*m+4-l),4)

def construct(a,m,l,seed):
    assert 4<=l<=a<=m
    rng=np.random.default_rng(seed)
    rr=ceildiv(l*(2*m-l+2),4)
    X=rng.integers(P,size=(rr,l),dtype=np.int64)
    Y=rng.integers(P,size=(rr,m),dtype=np.int64);Z=rng.integers(P,size=(rr,m),dtype=np.int64)
    XX=np.pad(np.eye(l,dtype=np.int64),((0,0),(0,a-l))); X=np.pad(X,((0,0),(0,a-l)))
    YY=rng.integers(P,size=(l,m+2),dtype=np.int64); ZZ=rng.integers(P,size=(l,m+2),dtype=np.int64)
    old=list(zip(X,Y,Z));v=l//4-1;s=l%4
    # 4v scalar evaluations and the 4+s core evaluations yield the open rank.
    # Remaining ordinary coordinates are killed by individual points.
    if s==0:
      for i in range(l,a):
        for j in range(v,m):
          x=np.zeros(a,dtype=np.int64);x[i]=1
          y=np.zeros(m,dtype=np.int64);y[j]=1
          old.append((x,y,y.copy()))
    else:
      for i in range(l,a):
        for j in range(v+2,m):
          x=np.zeros(a,dtype=np.int64);x[i]=1
          y=np.zeros(m,dtype=np.int64);y[j]=1
          old.append((x,y,y.copy()))
      for i in range(l,a,4):
        q=min(4,a-i);r0=ceildiv(q*(8-s),4)
        for _ in range(r0):
            x=np.zeros(a,dtype=np.int64);x[i:i+q]=rng.integers(P,size=q)
            y=np.zeros(m,dtype=np.int64);z=y.copy()
            y[v:v+2]=rng.integers(P,size=2);z[v:v+2]=rng.integers(P,size=2)
            old.append((x,y,z))
    assert len(old)==bound(a,m,l)
    return old,list(zip(XX,YY,ZZ))

def main():
    cases=[(5,5,5),(5,6,5),(6,6,4),(7,9,5),(8,10,5),(9,9,5),(10,11,6),(11,11,7),(12,12,9),(13,13,10),(14,14,11),(15,17,10),(16,17,11),(18,18,15),(20,20,16)]
    for a,m,l in cases:
        for seed in range(8145,8160):
            old,extra=construct(a,m,l,seed);shape,rr=literal(a,m,old,extra)
            if rr==shape[0]:break
            print('RETRY',a,m,l,seed,rr,shape,flush=True)
        assert rr==shape[0],(a,m,l,rr,shape)
        print('STRONG',a,m,l,len(old),shape,rr,'seed',seed,flush=True)
    print('ALL_STRONG_CASES',len(cases),flush=True)
if __name__=='__main__':main()
