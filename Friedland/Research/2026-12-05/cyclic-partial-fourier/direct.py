"""Independent literal coefficient-matrix test, including rectangular wings."""
import numpy as np
from random import Random
from math import ceil
from verify import rank
from partial import setup

def one(n,i):
    v=np.zeros(n,dtype=np.int64);v[i]=1;return v

def build(a,b,k,w,p,z,rng):
    roots=rng.sample(range(1,p),k)
    cells=[]
    for i in range(a):
        for j in range(b):
            if i==j and i<k:continue
            f=[1]
            for u in ([roots[i]] if i<k else [])+([roots[j]] if j<k else []):
                g=[0]*(len(f)+1)
                for h,x in enumerate(f):g[h]=(g[h]-x*u)%p;g[h+1]=(g[h+1]+x)%p
                f=g
            for d in range(w-len(f)+1):cells.append((i,j,d,np.array(f,dtype=np.int64)))
    full=[]; extra=[]; gains=[]
    for i in range(k,a):
        for j in range(k,b):full.append((one(a,i),one(b,j)))
    f1,d1=divmod(k*(w-1),w)
    f2,d2=divmod(k*(w-2),w)
    for i in range(k,a):
        for h in range(f1+bool(d1)):
            v=np.zeros(b,dtype=np.int64);v[:k]=[rng.randrange(p) for _ in range(k)]
            (full if h<f1 else extra).append((one(a,i),v))
            if h>=f1:gains.append(d1)
    for j in range(k,b):
        for h in range(f1+bool(d1)):
            v=np.zeros(a,dtype=np.int64);v[:k]=[rng.randrange(p) for _ in range(k)]
            (full if h<f1 else extra).append((v,one(b,j)))
            if h>=f1:gains.append(d1)
    for h in range(f2+bool(d2)):
        A=[rng.randrange(p) for _ in range(k)]
        for d in range(k-1):
            x=np.zeros(a,dtype=np.int64);y=np.zeros(b,dtype=np.int64)
            x[:k]=[A[i]*pow(z,d*i,p)%p for i in range(k)]
            y[:k]=[pow(z,-d*i,p) for i in range(k)]
            (full if h<f2 else extra).append((x,y))
            if h>=f2:gains.append(d2)
    # Keep Fourier rows in their prefix order when gains tie.
    extra=[x for _,x in sorted(zip(gains,extra),key=lambda z:-z[0])]
    gains.sort(reverse=True)
    P=full+extra
    A=np.zeros((len(P)*w,len(cells)),np.int64)
    for t,(x,y) in enumerate(P):
        for c,(i,j,d,f) in enumerate(cells):A[t*w+d:t*w+d+len(f),c]=x[i]*y[j]*f%p
    return A,len(full),gains

def audit():
    count=0;prefixes=0
    for a,b,k,w in [(5,6,4,3),(6,7,5,4),(7,8,6,5),(7,7,7,6),(8,9,7,6),(8,8,8,7),(9,10,8,6),(10,10,9,7),(5,8,5,3),(7,9,6,4)]:
        for p0 in [10000,20000]:
            p,z,_=setup(k,p0);rng=Random(20261205+p+a+b+w)
            A,q0,gains=build(a,b,k,w,p,z,rng)
            defect=int((k,w)==(4,3))
            assert rank(A[:q0*w],p)==q0*w-defect
            assert rank(A,p)==A.shape[1]
            for j in range(len(gains)+1):
                got=rank(A[:(q0+j)*w],p)
                assert got>=q0*w-defect+sum(gains[:j]),(a,b,k,w,j,got)
                prefixes+=1
            count+=1
            print('PASS',a,b,k,w,p,'D',A.shape[1],'q0',q0,'q1',A.shape[0]//w,'defect',defect,flush=True)
    print('TOTAL',count,'prefixes',prefixes,flush=True)
if __name__=='__main__':audit()
