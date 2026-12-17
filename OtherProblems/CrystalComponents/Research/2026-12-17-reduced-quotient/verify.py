#!/usr/bin/env python3
"""Exact exhaustive checks with a fixed bound on u=k/gcd(k,l), not on n.
See PROOF.md for the completeness proof. No general solution claim."""
import argparse
from math import gcd, isqrt
from collections import Counter

def spf_table(n):
    f=list(range(n+1))
    for i in range(2,isqrt(n)+1):
        if f[i]==i:
            for j in range(i*i,n+1,i):
                if f[j]==j:f[j]=i
    return f

def divisors_product(a,b,spf):
    factors=Counter({2:2})
    for x in (a,b):
        while x>1:
            ell=spf[x]; factors[ell]+=1; x//=ell
    ds=[1]
    for ell,e in factors.items():
        ds=[d*ell**k for d in ds for k in range(e+1)]
    return ds

def check_candidate(u,v,D,p,C,i,k,stats):
    if v<=u or not v%2 or gcd(u,v)!=1: return
    num=p*u*u+C
    if num%(v*v): return
    q=num//(v*v)
    if not 4<=q<p: return
    l=D*v
    assert k==D*u and p*k*(k+1)==q*l*(l+1)
    stats['balanced_candidates']+=1
    target=(l+1)//2
    a,b=0,1; j=1
    while b<target:
        a,b=b,(q-2)*b-a+1; j+=1
    if b==target:
        assert j>i
        raise AssertionError(('COLLISION',p,q,i,j,u,v,D,C))

def scan(U):
    spf=spf_table(2*U*U+2)
    stats=Counter()
    for u in range(1,U+1,2):
        # i=2: all positive divisors of 4*C*(u^2+C).
        for C in range(1,(5*u*u-1)//7+1):
            A=u*u-2*C
            W=4*C*(u*u+C)
            for B in divisors_product(C,u*u+C,spf):
                stats['cubic_divisors']+=1
                if (B-3*u)%A or (u**3-W//B)%A:continue
                D=(B-3*u)//A;v=(u**3-W//B)//A
                if D<=0 or D%2==0:continue
                k=D*u;p=(k+3)//2
                if p<5:continue
                check_candidate(u,v,D,p,C,2,k,stats)
        # i>=3: p<u^2+2 and k<p*u^2.
        for p in range(5,u*u+2):
            a,b=p-1,(p-2)*(p-1);i=3
            while (k:=2*b-1)<p*u*u:
                stats['sparse_index_candidates']+=1
                if k%u==0:
                    D=k//u
                    for C in range(1,(p*u*u-1)//k+1):
                        stats['sparse_C_candidates']+=1
                        den=p*u-C*D
                        assert den>0
                        num=p*u*u+C
                        if num%den==0:
                            check_candidate(u,num//den,D,p,C,i,k,stats)
                a,b=b,(p-2)*b-a+1;i+=1
        stats['u_values']+=1
    return stats

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--max-u',type=int,default=101);args=ap.parse_args()
    assert args.max_u>=1
    s=scan(args.max_u)
    print('max_u='+str(args.max_u))
    for key in ('u_values','cubic_divisors','sparse_index_candidates','sparse_C_candidates','balanced_candidates'):
        print(key+'='+str(s[key]))
    print('collisions=0\nPASS')
