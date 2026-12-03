#!/usr/bin/env python3
"""Original local matrices and one global matrix for the two-axis growth theorem."""
from math import gcd
from verify_F039 import F,rank
import numpy as np

def cd(x,y):return -(-x//y)

def original(a,b,n,x,y,z,P):
    r=len(x); M=np.zeros((a,b,n,r*(a+b+n)),dtype=np.int64)
    for t in range(r):
        off=t*(a+b+n)
        for i in range(a): M[i,:,:,off+i]=y[t,:,None]*z[t,None,:]%P
        for j in range(b): M[:,j,:,off+a+j]=x[t,:,None]*z[t,None,:]%P
        for l in range(n): M[:,:,l,off+a+b+l]=x[t,:,None]*y[t,None,:]%P
    return M.reshape(a*b*n,-1)

def check(a0,n,h,a,L,B,P,global_test=False):
    m=(a0-1)*(n-1)+1-h; d0=a0*n-m; b=n*L;r=m*L;B0=m+h
    assert B>=B0
    R=m+h*a0+cd(d0*(B-B0),n)
    p=a-a0;Q=cd(p*(B*n-m),n)
    assert p>0 and R+Q<=r
    assert cd(a*b*B,a+b+B-2)==r
    inv=np.array([0]+[pow(i,-1,P) for i in range(1,P)],dtype=np.int64)
    rng=np.random.default_rng(20261202+a*1000+n*10+P)
    for attempt in range(1,6):
        X=rng.integers(0,P,(R,a0),dtype=np.int64);Y=rng.integers(0,P,(R,B),dtype=np.int64);Z=np.zeros((R,n),dtype=np.int64);Z[:m]=rng.integers(0,P,(m,n),dtype=np.int64)
        base=original(a0,B,n,X,Y,Z,P)
        rb=rank(base,P,inv)
        if rb!=a0*B*n: continue
        # Identical marked pairs (Y_s,Z_s) for the added first-axis coordinates.
        XD=rng.integers(0,P,(Q,p),dtype=np.int64);YD=rng.integers(0,P,(Q,B),dtype=np.int64)
        mixed=np.zeros((m*p+n*Q,p*B*n),dtype=np.int64)
        yz=(Y[:m,:,None]*Z[:m,None,:]).reshape(m,B*n)%P
        for i in range(p):mixed[i*m:(i+1)*m,i*B*n:(i+1)*B*n]=yz
        for t in range(Q):
            for k in range(n):mixed[m*p+t*n+k,k::n]=(XD[t,:,None]*YD[t,None,:]).ravel()%P
        rg=rank(mixed,P,inv)
        if rg!=p*B*n:continue
        XX=np.concatenate([np.pad(X,((0,0),(0,p))),np.pad(XD,((0,0),(a0,0)))],axis=0);YY=np.concatenate([Y,YD]);ZZ=np.concatenate([Z,np.zeros((Q,n),dtype=np.int64)])
        final=original(a,B,n,XX,YY,ZZ,P);rf=rank(final,P,inv)
        assert rf==a*B*n
        print('ACTUAL_GROWTH', (a,n*L,B), 'GF',P,'base',base.shape,rb,'increment',mixed.shape,rg,'assembled',final.shape,rf,'r_local',R+Q,'attempt',attempt,flush=True);break
    else:raise AssertionError(('no witness',a0,n,h,a,L,B,P,rb,rg))
    if global_test:
        for attempt in range(1,6):
            x=rng.integers(0,P,(r,a),dtype=np.int64);y=rng.integers(0,P,(r,B),dtype=np.int64);z=np.zeros((r,b),dtype=np.int64)
            for i in range(L):z[i*m:(i+1)*m,i*n:(i+1)*n]=rng.integers(0,P,(m,n),dtype=np.int64)
            J=original(a,B,b,x,y,z,P);rr=rank(J,P,inv)
            if rr==a*B*b:
                print('GLOBAL_ORIGINAL',(a,b,B),'GF',P,'shape',J.shape,'rank',rr,'attempt',attempt,flush=True);break
        else:raise AssertionError('global failed')

def arithmetic():
    perfect=rounded=0;ma=0
    for n in range(4,81):
        m=n*(n-1);a0=n+1;d0=2*n;B0=m+1
        for q in range(2,n):
            a=n-1+q;p=q-2;d=n*q
            for L in [n,n+1,n+5,2*n+1]:
                b=n*L;s=a+b-2;B=m*s//d;r=m*L
                assert a<=b<=B<=(a-1)*(b-1) and B>=B0
                rr=cd(a*b*B,s+B)
                R=m+a0+cd(d0*(B-B0),n);Q=cd(p*(B*n-m),n)
                assert R+Q<=r
                assert F(B*n-m,n)<=B
                if (m*s)%d==0:
                    assert rr==r;perfect+=1
                if q*q<=a:
                    assert rr==r;rounded+=1
                ma=max(ma,(q-2)*(n-1)+1)
    print('GROWTH_FAMILY_ARITHMETIC','perfect',perfect,'rounded_sufficient',rounded,'max_h',ma,flush=True)

if __name__=='__main__':
    arithmetic()
    check(5,4,1,6,3,16,1009,True)
    check(5,4,1,6,3,16,1013)
    check(6,5,1,7,3,26,1009)
    check(6,5,1,7,3,26,1013)
    import sys
    if "--large" in sys.argv:
        check(7,6,1,10,6,44,1009)
    print('ALL_GROWTH_REGRESSIONS_PASS',flush=True)
