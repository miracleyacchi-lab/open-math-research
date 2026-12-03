#!/usr/bin/env python3
"""Exact GF(p) audit of one-extra-column rectangular pencil (b=2+n*t).
Local: a=n+1,b=2+n*t,c=n,r=(n+1)*((n-1)*t+1).
The extra q=1 column is killed by n first-order mark perturbations.
"""
import argparse,json,time
import numpy as np
from friedland_marked_rectangular_local import points as base_points
from friedland_square_rank_bminus1_local import rank_mod_numpy

def points(n,t,eps_inner=2,eps_arm=2,eps_res=2):
    assert n>=3 and t>=1
    m=n+1;b=2+n*t;c=n
    base=base_points(n,t,eps_inner,eps_arm)
    pts=[]
    for x,y,z in base:
        pts.append((x,y+[0],z))
    # The one exterior remainder column is the final coordinate b-1.
    for i in range(1,m):
        x=[int(k==i)+eps_res*int(k==0) for k in range(m)]
        y=[0]*b;y[-1]=1
        pts.append((x,y,[0]*c))
    # Padding one additional term makes the number of labels divisible by m.
    # It is unmarked for this particular local specialization.
    pts.append(([0]*m,[0]*b,[0]*c))
    r=m*((n-1)*t+1)
    assert len(pts)==r,(n,t,len(pts),r)
    return pts

def local_matrix(n,t,eps_inner=2,eps_arm=2,eps_res=2):
    a=n+1;b=2+n*t;c=n;pts=points(n,t,eps_inner,eps_arm,eps_res);r=len(pts)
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

def ceil_div(a,b):return (a+b-1)//b

def shape(n,t):
    a=n+1;b=2+n*t;h=(n-1)*t+1;c=n*h;r=a*h
    D=a+b+c-2
    assert a<=b<=c<=(a-1)*(b-1)
    assert ceil_div(a*b*c,D)==r
    assert r*D-a*b*c==r
    return a,b,c,r

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--max-n',type=int,default=9);ap.add_argument('--max-t',type=int,default=4);ap.add_argument('--p',type=int,default=101)
    args=ap.parse_args();total=0
    for n in range(3,args.max_n+1):
        for t in range(1,args.max_t+1):
            a,b,c,r=shape(n,t)
            M=local_matrix(n,t);start=time.perf_counter();rank=rank_mod_numpy(M,args.p)
            data={'n':n,'t':t,'global_shape':[a,b,c],'r':r,'local_shape':[a,b,n], 'rows':M.shape[0],'cols':M.shape[1],'rank':rank,'full':rank==M.shape[0],'seconds':round(time.perf_counter()-start,3)}
            print(json.dumps(data),flush=True)
            if not data['full']:raise AssertionError(data)
            total+=1
    print('ALL_ONE_COLUMN_RESIDUE_LOCAL_GF101_TESTS_PASSED',total,flush=True)
