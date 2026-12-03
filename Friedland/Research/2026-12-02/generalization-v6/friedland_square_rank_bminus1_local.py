#!/usr/bin/env python3
"""Exact GF(p) rank audit of marked-(n+1) local construction for rank n^2-1.
This verifies finite instances of the all-n polynomial perturbation argument.
"""
import json,argparse,time
import numpy as np

def local_factors(n,eps=2):
    m=n+1; r=n*n-1; c=n
    factors=[]
    # m marked diagonal rank-one points with z vectors of uniform matroid U_(m-1),m.
    for i in range(m):
        x=[int(t==i) for t in range(m)]
        y=x[:]
        z=[int(t==i) if i<c else 1 for t in range(c)]
        factors.append((x,y,z))
    # r-m=m(m-3) additional rank-one points with z=0; all indices cyclic.
    for i in range(m):
        for j in range(m):
            if j in (i,(i+1)%m,(i+2)%m):continue
            x=[int(t==i)+eps*int(t==(j-1)%m) for t in range(m)]
            y=[int(t==j)+eps*int(t==(i+2)%m) for t in range(m)]
            factors.append((x,y,[0]*c))
    assert len(factors)==r,(n,len(factors),r)
    return factors

def rank_mod_numpy(M,p):
    M=M.copy()%p
    rank=0;nr,nc=M.shape
    for col in range(nc):
        if rank==nr:break
        ix=np.flatnonzero(M[rank:,col]);
        if len(ix)==0:continue
        row=rank+int(ix[0]);M[[rank,row]]=M[[row,rank]]
        v=pow(int(M[rank,col]),-1,p)
        if v!=1:M[rank,col:]=M[rank,col:]*v%p
        mult=M[rank+1:,col].copy();nz=np.flatnonzero(mult)
        if len(nz):
            ids=rank+1+nz
            M[ids,col:]=(M[ids,col:]-mult[nz,None]*M[rank,col:])%p
        rank+=1
    return rank

def tangent_matrix(n,eps=2):
    m=n+1;c=n;fac=local_factors(n,eps);r=len(fac);cols=r*(2*m+c)
    M=np.zeros((m*m*c,cols),dtype=np.int32)
    for t,(x,y,z) in enumerate(fac):
        o=t*(2*m+c)
        X=np.array(x,dtype=np.int32);Y=np.array(y,dtype=np.int32);Z=np.array(z,dtype=np.int32)
        for k in np.flatnonzero(Z):
            for j in np.flatnonzero(Y):M[(np.arange(m)*m+j)*c+k,o+np.arange(m)]=Y[j]*Z[k]
            for i in np.flatnonzero(X):M[(i*m+np.arange(m))*c+k,o+m+np.arange(m)]=X[i]*Z[k]
        for i in np.flatnonzero(X):
            for j in np.flatnonzero(Y):M[(i*m+j)*c+np.arange(c),o+2*m+np.arange(c)]=X[i]*Y[j]
    return M

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--max-n',type=int,default=13);ap.add_argument('--p',type=int,default=101)
    args=ap.parse_args()
    output=[]
    for n in range(3,args.max_n+1):
        M=tangent_matrix(n,2); t=time.perf_counter()
        actual=rank_mod_numpy(M,args.p)
        out={'n':n,'m':n+1,'local_slices':n,'r':n*n-1,'rows':M.shape[0],'cols':M.shape[1],'rank':actual,'full':actual==len(M),'p':args.p,'sec':round(time.perf_counter()-t,3)}
        output.append(out)
        print(json.dumps(out),flush=True)
    assert all(t['full'] for t in output)
    print(f'MARKED_LOCAL_EPS2_ALL_TESTED_FORMATS_GF{args.p}_FULL_ROW_RANK',flush=True)
