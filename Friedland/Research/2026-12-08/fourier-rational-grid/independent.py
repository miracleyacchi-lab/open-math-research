"""Rebuild all base matrices with separate loops; verify via integer C++ GF1009 elimination."""
import subprocess,struct,sys
from pathlib import Path
from random import Random
import numpy as np
from base import cases,counts
D=Path(__file__).parent
exe='/tmp/friedland_independent_1009'
subprocess.run(['g++','-O3','-std=c++17',str(D/'independent.cpp'),'-o',exe],check=True)

def build(a,p,q,r,ny,nz,seed):
    rng=Random(seed);P=1009;out=[]
    def v(n):return [rng.randrange(1,P) for _ in range(n)]
    def row(x,y):
        for k in range(q):
            M=np.zeros((a,p,q),dtype=np.uint16)
            for i in range(a):
                for j in range(p):M[i,j,k]=x[i]*y[j]%P
            out.append(M.ravel())
    def col(x,z):
        for j in range(p):
            M=np.zeros((a,p,q),dtype=np.uint16)
            for i in range(a):
                for k in range(q):M[i,j,k]=x[i]*z[k]%P
            out.append(M.ravel())
    for _ in range(r):
        x,y,z=v(a),v(p),v(q)
        for i in range(a):
            M=np.zeros((a,p,q),dtype=np.uint16)
            for j in range(p):
                for k in range(q):M[i,j,k]=y[j]*z[k]%P
            out.append(M.ravel())
        row(x,y);col(x,z)
    for _ in range(ny):row(v(a),v(p))
    for _ in range(nz):col(v(a),v(q))
    return np.array(out,dtype='<u2')

if __name__=='__main__':
    u,n=map(int,sys.argv[1:3]);done=0
    for b,c,p,q in cases(u,n):
        a,r,ny,nz=counts(u,n,b,c,p,q)
        for seed in (0,1,2):
            M=build(a,p,q,r,ny,nz,seed)
            raw=struct.pack('<ii',*M.shape)+M.tobytes()
            R=int(subprocess.run([exe],input=raw,stdout=subprocess.PIPE,check=True).stdout)
            if R==a*p*q:break
        assert R==a*p*q,(b,c,p,q,R)
        print(u,n,b,c,p,q,seed,R,flush=True);done+=1
    print('INDEPENDENT COMPLETE',done,flush=True)
