#!/usr/bin/env python3
"""Explicit all-a,b boundary and last-plateau tangent witnesses.
Proof is in FRIEDLAND_UNIFORM_GENERAL_20261202.md; finite modular
regressions independently reconstruct the exact original Jacobian.
"""
import numpy as np
from math import ceil

def witness(a,b,c):
    p,q=a-1,b-1;B=p*q
    assert 3<=a<=b and 1<=c<=B+1
    vectors=[([1]+[0]*p,[1]+[0]*q,[int(k==B) if c==B+1 else 0 for k in range(c)])]
    for i in range(1,p+1):
        for j in range(1,q+1):
            x=[0]*a;y=[0]*b;z=[0]*c
            x[0],x[i]=j,1
            y[0],y[j]=i,1
            slot=(i-1)*q+(j-1)
            if slot<c:z[slot]=1
            vectors.append((x,y,z))
    return vectors

def local_jacobian(a,b,mark,prime):
    pts=witness(a,b,(a-1)*(b-1));N=a*b;p,q=a-1,b-1
    A=np.zeros((N,(p*q+1)+a+b),dtype=np.int64)
    for i in range(a):
        for j in range(b):
            r=i*b+j
            for t,(x,y,z) in enumerate(pts):A[r,t]=x[i]*y[j]%prime
            x,y,z=pts[mark]
            A[r,p*q+1+i]=y[j]%prime
            A[r,p*q+1+a+j]=x[i]%prime
    return A

def full_jacobian(a,b,c,prime):
    pts=witness(a,b,c)
    N=a*b*c;nr=len(pts);W=nr*(a+b+c)
    M=np.zeros((N,W),dtype=np.int64)
    for t,(x,y,z) in enumerate(pts):
        off=t*(a+b+c)
        for i in range(a):
            for j in range(b):
                for k in range(c):
                    row=(i*b+j)*c+k
                    M[row,off+i]=y[j]*z[k]%prime
                    M[row,off+a+j]=x[i]*z[k]%prime
                    M[row,off+a+b+k]=x[i]*y[j]%prime
    return M

def rank_mod(A,p):
    M=A.copy()%p;n,m=M.shape;r=0
    for j in range(m):
        if r==n:break
        nz=np.flatnonzero(M[r:,j]);
        if nz.size==0:continue
        k=r+int(nz[0]);M[[r,k]]=M[[k,r]]
        inv=pow(int(M[r,j]),-1,p)
        M[r,j:]=M[r,j:]*inv%p
        ids=np.flatnonzero(M[r+1:,j])+r+1
        if ids.size:M[ids,j:]=(M[ids,j:]-M[ids,j,None]*M[r,j:])%p
        r+=1
    return r

def main():
    checked=0; primes=(101,103)
    for a,b in [(3,3),(3,4),(3,7),(4,4),(4,6),(5,5),(5,7),(6,6),(7,9),(8,8),(9,11)]:
        B=(a-1)*(b-1)
        for k in [1,B//2+1,B]:
            mark=k
            for prime in primes:
                l=rank_mod(local_jacobian(a,b,mark,prime),prime)
                assert l==a*b,(a,b,k,prime,l)
                checked+=1
        if a*b*(B+1)<=350:
            for c in sorted(set([1,max(1,B//2),B,B+1])):
                for prime in primes:
                    M=full_jacobian(a,b,c,prime)
                    rk=rank_mod(M,prime)
                    assert rk==a*b*c,(a,b,c,rk)
                    print('FULL_TANGENT',a,b,c,M.shape,rk,'mod',prime,flush=True)
    print('LOCAL_EXPLICIT_CERTIFICATES_PASSED',checked,flush=True)
if __name__=='__main__': main()
