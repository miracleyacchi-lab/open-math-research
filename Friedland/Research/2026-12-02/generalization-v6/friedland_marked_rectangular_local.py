#!/usr/bin/env python3
"""Independent exact GF(p) audit of (n+1)x(1+n*t)x n marked-pencil local map.
The proof for all n,t is by simultaneous polynomial perturbation.
"""
import argparse,json,time
import numpy as np
from friedland_square_rank_bminus1_local import rank_mod_numpy

def points(n,t,eps_inner=2,eps_arm=2):
    assert n>=3 and t>=1
    m=n+1;b=1+n*t;c=n
    pts=[]
    # Marked diagonal, with n+1 third vectors any n independent.
    for i in range(m):
        x=[int(k==i) for k in range(m)]
        y=[int(k==i) for k in range(b)]
        z=[int(k==i) if i<n else 1 for k in range(n)]
        pts.append((x,y,z))
    # Inner test points: z=0.
    for i in range(m):
        for j in range(m):
            if j in (i,(i+1)%m,(i+2)%m):continue
            x=[int(k==i)+eps_inner*int(k==(j-1)%m) for k in range(m)]
            y=[int(k==j)+eps_inner*int(k==(i+2)%m) for k in range(b)]
            pts.append((x,y,[0]*c))
    # Each block of n exterior columns needs m*(n-1) arm test points.
    for g in range(t-1):
        offset=m+g*n
        for i in range(m):
            ti=i+1
            for ell in range(1,n):
                x=[int(k==i)+eps_arm*int(k==(i+ell)%m) for k in range(m)]
                y=[0]*b
                y[offset]=-ti
                y[offset+1]=1
                if ell>=2:y[offset+ell]+=1
                pts.append((x,y,[0]*c))
    assert len(pts)==(n*n-1)*t,(n,t,len(pts),(n*n-1)*t)
    return pts

def tangent(n,t,ei=2,ea=2):
    pts=points(n,t,ei,ea);a=n+1;b=1+n*t;c=n;r=len(pts)
    M=np.zeros((a*b*c,r*(a+b+c)),dtype=np.int32)
    for h,(x,y,z) in enumerate(pts):
        o=h*(a+b+c)
        X=np.array(x,dtype=np.int32);Y=np.array(y,dtype=np.int32);Z=np.array(z,dtype=np.int32)
        for k in np.flatnonzero(Z):
            for j in np.flatnonzero(Y):M[(np.arange(a)*b+j)*c+k,o+np.arange(a)]=Y[j]*Z[k]
            for i in np.flatnonzero(X):M[(i*b+np.arange(b))*c+k,o+a+np.arange(b)]=X[i]*Z[k]
        for i in np.flatnonzero(X):
            for j in np.flatnonzero(Y):M[(i*b+j)*c+np.arange(c),o+a+b+np.arange(c)]=X[i]*Y[j]
    return M

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--max-n',type=int,default=9);ap.add_argument('--max-t',type=int,default=4);ap.add_argument('--p',type=int,default=101)
    args=ap.parse_args();good=0
    for n in range(3,args.max_n+1):
        for t in range(1,args.max_t+1):
            M=tangent(n,t);start=time.perf_counter();rank=rank_mod_numpy(M,args.p)
            data={'n':n,'t':t,'local_shape':[n+1,1+n*t,n],'r':(n*n-1)*t,'rows':M.shape[0],'cols':M.shape[1],'rank':rank,'full':rank==M.shape[0],'seconds':round(time.perf_counter()-start,3)}
            print(json.dumps(data),flush=True)
            if not data['full']:raise AssertionError(data)
            good+=1
    print('ALL_MARKED_RECTANGULAR_LOCAL_TESTS_PASSED',good,flush=True)
