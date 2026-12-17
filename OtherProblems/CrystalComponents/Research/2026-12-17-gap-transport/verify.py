#!/usr/bin/env python3
"""Exact finite diagnostics for bounded reduced-quotient gap. Not a global proof."""
from collections import Counter
from math import gcd
import argparse


def gap_bound(w):
    # log(6w) < (7/10)*bit_length(6w), see PROOF.md.
    return max(25*w, (42*w*(6*w).bit_length()+9)//10)


def factors(n, out):
    a=2
    while a*a<=n:
        while n%a==0:
            out[a]+=1
            n//=a
        a+=1
    if n>1: out[n]+=1


def divisors(*args):
    f=Counter()
    for n in args: factors(n,f)
    ds=[1]
    for a,e in f.items(): ds=[d*a**b for d in ds for b in range(e+1)]
    return ds


def check(u,v,D,p,C,i,k,stats):
    if D<=0 or D%2==0 or p<5 or C<=0: return
    assert gcd(u,v)==1 and k==D*u
    a=p*u*u+C
    if a%(v*v): return
    q=a//(v*v)
    if not 4<=q<p: return
    l=D*v
    assert p*k*(k+1)==q*l*(l+1)
    stats['balanced_candidates']+=1
    if i==2:
        d=gcd(p,q); P=p//d; Q=q//d
        R=gcd(P,l); B=P//R; z=l//R
        assert (Q*z-6*B)%R==0
        h=(Q*z-6*B)//R
        assert R*(4*d*d*B**3-h*z)==10*d*B*B+h+6*B*z
        assert p<34*d**3*B**5
        if d==1: assert B>1
    target=(l+1)//2
    a,b=0,1; j=1
    while b<target:
        a,b=b,(q-2)*b-a+1; j+=1
    if b==target:
        raise AssertionError(('COLLISION',i,j,p,q,u,v,D,C))


def scan(W):
    s=Counter()
    for w in range(2,W+1,2):
        cap=gap_bound(w)
        for u in range(3,cap+1,2):
            if gcd(u,w)>1:continue
            v=u+w; s['ratio_candidates']+=1
            # Cubic branch: B0*(Dv+1)=u*w*(3v-u), B0=2Cv-u^2w.
            for B0 in divisors(u,w,3*v-u):
                s['cubic_divisors']+=1
                W0=u*w*(3*v-u)
                if (W0//B0-1)%v or (B0+u*u*w)%(2*v):continue
                D=(W0//B0-1)//v; C=(B0+u*u*w)//(2*v)
                if D<=0 or D%2==0:continue
                k=D*u; p=(k+3)//2
                check(u,v,D,p,C,2,k,s)
            # Sparse branch: (p-2)*v < u^2*w, k*v < p*u^2*w.
            for p in range(5,2+(u*u*w-1)//v+1):
                s['sparse_parameter_candidates']+=1
                a,b=p-1,(p-2)*(p-1);i=3
                while (k:=2*b-1)*v<p*u*u*w:
                    s['sparse_index_candidates']+=1
                    if k%u==0:
                        D=k//u
                        if (p*u*w)%(D*v+1)==0:
                            C=p*u*w//(D*v+1)
                            check(u,v,D,p,C,i,k,s)
                    a,b=b,(p-2)*b-a+1;i+=1
        s['gap_values']+=1
    return s


def diagnostic():
    # Adjacent T factors and growth ratio bound for the actual crystal sequence.
    count=0
    for q in range(4,151):
        L=[0,1]
        for _ in range(1,42): L.append((q-2)*L[-1]-L[-2])
        T=[0]+[L[m//2] if m%2==0 else L[m//2]+L[m//2+1] for m in range(1,81)]
        for j in range(3,80):
            a,b=T[j],T[j+1]; t=a*b
            assert gcd(a,b)==gcd(a,2*t-1)==gcd(b,2*t-1)==1
            assert min(a,b)>=2 and max(a,b)<q*min(a,b)
            N=2*q*t*(2*t-1)
            assert N>4*max(a,b)**3
            assert N>=3*q*t*t and 8*t>=3*q*q
            count+=1
    return count

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--max-gap',type=int,default=20);a=ap.parse_args()
    assert a.max_gap>=2
    s=scan(a.max_gap)
    print('max_gap='+str(a.max_gap))
    for k in ('gap_values','ratio_candidates','cubic_divisors','sparse_parameter_candidates','sparse_index_candidates','balanced_candidates'):
        print(k+'='+str(s[k]))
    print('factor_diagnostics='+str(diagnostic()))
    print('collisions=0\nPASS')
