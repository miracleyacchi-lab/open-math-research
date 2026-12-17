#!/usr/bin/env python3
"""Exact diagnostics and exhaustive bounded-complement check used in the paper proof.
No bound on crystal size is assumed for the complement <= 25 subproblem.
See PROOF.md for completeness and the arbitrary-parameter arguments.
"""
from math import gcd, isqrt
from collections import Counter
from time import monotonic
import argparse


def t(x,i):
    a,b=0,1
    for _ in range(1,i): a,b=b,(x-2)*b-a+1
    return b


def K(x,i): return 2*t(x,i)-1


def N(x,i):
    k=K(x,i); return x*k*(k+1)


def eta(i): return i if i%2 else i+1


def icbrt(n):
    lo,hi=0,1 << ((n.bit_length()+2)//3)
    while lo<hi:
        mid=(lo+hi+1)//2
        if mid**3<=n: lo=mid
        else: hi=mid-1
    return lo


def factor(n):
    f={};d=2
    while d*d<=n:
        while n%d==0:
            f[d]=f.get(d,0)+1;n//=d
        d=3 if d==2 else d+2
    if n>1:f[n]=f.get(n,0)+1
    return f


def crystal_pairs(n):
    return [(a,n//a) for a in range(3,isqrt(n)+1,2)
            if n%a==0 and (a+n//a)**2%((a+1)*(n//a+1))==0]


def finite_rows():
    rows={(6,3),(9,3),(18,3),(10,4),(5,5),(5,6),(7,6)}
    rows.update((x,3) for x in (5,6,8,9,10,18))
    rows.update((x,4) for x in (5,6,8,10,18))
    for x,i in sorted(rows):
        n=N(x,i)-1; pairs=crystal_pairs(n)
        assert len(pairs)==1,(x,i,n,pairs)
        assert (sum(pairs[0]))**2==x*(pairs[0][0]+1)*(pairs[0][1]+1)
        print('unique',x,i,n,pairs)
    for x,i in [(6,8),(18,8),(9,5),(9,6),(130,4)]:
        f=factor(t(x,i));assert len(set(f)-{2})>=3
        print('three odd t factors',x,i,t(x,i),f)
    for x,i in [(5,11),(5,12)]:assert gcd(x,t(x,i)*K(x,i))==1
    for p,q in [(5,4),(6,4),(6,5),(7,5)]:
        assert all(N(p,3)!=N(q,j) for j in range(4,21)) and N(q,20)>N(p,3)
    assert [(a,N(2**a+2,4)%9,(N(2**a+2,4)+1)%9) for a in (1,3,5)]==[(1,8,0),(3,2,3),(5,5,6)]
    assert {N(p,2)%3 for p in range(3)}=={0,1}
    assert {N(p,3)%3 for p in range(3)}=={0}
    assert pow(2,14,25)==9 and len({pow(2,a,25) for a in range(20)})==20
    print('finite rows and congruences PASS',len(rows),flush=True)


def complement_superset(M):
    # Uses prior packet's two exhaustive necessary-condition supersets.
    # For i=2, l <= 3Mp implies q < (3M)^3 and l < (3M)^3 q.
    # For i>=3, k < p M^2 eta(i)^2. This also covers q=4 and small complement of k.
    limit=(3*M)**3; S=Counter()
    for q in range(4,limit):
        a,b=t(q,2),t(q,3); j=3
        while (l:=2*b-1)<limit*q:
            n=q*l*(l+1);p=icbrt(n//4)+1;S['cubic_rows']+=1
            assert p<=q or N(p,2)!=n,('balanced cubic',p,q,j)
            a,b=b,(q-2)*b-a+1;j+=1
    i=3
    while 2**(i-1)<5*M*M*(i+1)**2:
        B=M*M*eta(i)**2
        for p in range(5,B+2):
            if (p-3)**(i-1)>=p*B:break
            k=K(p,i)
            if k>=p*B:continue
            n=p*k*(k+1);S['sparse_rows']+=1
            for q in range(4,p):
                if N(q,i+1)>n:break
                S['sparse_q_candidates']+=1
                if n%q:continue
                S['sparse_divisible']+=1
                l=(isqrt(1+4*(n//q))-1)//2
                assert not (l>k and l%2 and l*(l+1)==n//q),('balanced sparse',p,i,q,k,l)
        i+=1
    print('bounded complement PASS',dict(M=M,first_failed_index=i,**S),flush=True)


def transport_diagnostics():
    # Balanced quotient examples; not claimed to be actual crystal collisions.
    count=0
    for k in range(7,180,2):
        for l in range(k+2,220,2):
            a,b=l*(l+1),k*(k+1);d=gcd(a,b)
            for scale in range(1,4):
                p,q=scale*a//d,scale*b//d
                if q<4:continue
                D=gcd(k,l);u,v=k//D,l//D;g,h=gcd(p,v),gcd(q,u)
                assert ((p//g)*u*(v-u))%(l+1)==0
                assert ((q//h)*v*(v-u))%(k+1)==0
                assert (l+1)%(u//h)==0 and (k+1)%(v//g)==0
                assert k*h<p*u*u
                assert 27*g*k<4*p*v*v
                C=q*v*v-p*u*u
                assert C>0 and C%(g*h)==0
                assert C*(l+1)==p*u*(v-u) and C*(k+1)==q*v*(v-u)
                assert k*g*h<p*u*u and k*g*h<q*v*v
                assert k*k<p*q*(u//h)**2*(v//g)**2
                count+=1
    print('transport diagnostics PASS',count,flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--max-complement',type=int,default=25)
    args=ap.parse_args();assert args.max_complement>=1
    start=monotonic();finite_rows();complement_superset(args.max_complement);transport_diagnostics()
    print('ALL PASS seconds',round(monotonic()-start,3),flush=True)
