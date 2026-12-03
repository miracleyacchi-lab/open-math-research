#!/usr/bin/env python3
"""Exact certificates excluding one-leaf cyclotomic groups at bounded transfer cost.
No external dependencies. Incomplete searches are explicitly reported.
"""
from fractions import Fraction as Q
from math import isqrt
from functools import lru_cache
import json, argparse

MAX_PRIME=10**12
MAX_NODES=100000
class Limit(Exception): pass
@lru_cache(None)
def prime(n):
    if n<2:return False
    if n%2==0:return n==2
    if n>MAX_PRIME:raise Limit(f'trial division limit: {n}')
    return all(n%d for d in range(3,isqrt(n)+1,2))

def ordinary(n,source):
    return n>2 and n!=5 and (source=='five' or n%3==1) and prime(n)

def smooth(limit):
    a=2
    while a<=limit:
        m=a
        while m<=limit:
            yield m
            m*=5
        a*=2

def floor(x):return x.numerator//x.denominator

def ceil(x):return -floor(-x)

def normalized(w,source):
    p,b=(5,2) if source=='binary' else (2,5)
    n=p**w; d=1
    while d*b<=n:d*=b
    return Q(n,d)

def ceil_log(n,b):
    k=0;x=1
    while x<n:k+=1;x*=b
    return k

def gap_certificate(w,source):
    T=normalized(w,source)
    b,Tmax,B=(2,Q(3,2),4) if source=='binary' else (5,Q(2),5)
    assert 1<T<b and T!=Tmax
    # All possible N=p^w b^z: adjacent candidates T/b <1 and b*T>=b.
    # R>1-1/x excludes N<1 if x >=1/(1-T/b).
    # F=N/R>N(1-1/x) excludes N>=b if x>=b/(b-Tmax).
    grid_min=max(2,ceil(1/(1-T/b)),ceil(Q(b)/(b-Tmax)))
    if T>Tmax:
        x_min=max(grid_min,ceil(T/(T-Tmax)))
        return dict(w=w,source=source,target=str(T),type='above_total',x_min=x_min,qpower_min=ceil_log(x_min,B))
    leaf_cap=floor(1+2/(T-1))
    if leaf_cap>MAX_PRIME:raise Limit('leaf limit')
    # Empty forest and all leaves beyond leaf_cap.
    gamma=min(T-1,T-Q(leaf_cap+2,leaf_cap))
    assert gamma>0
    nodes=[]; stack=[]; leaf_count=0
    for m in sorted(smooth(leaf_cap+1)):
        p=m-1
        if ordinary(p,source):
            leaf_count+=1; stack.append((p,Q(p+1,p),(p,)))
    while stack:
        p,F,path=stack.pop()
        if len(nodes)>=MAX_NODES:raise Limit('node limit')
        U=F*p/(p-1)
        assert F!=T # denominator coprime to b, target denominator a positive b power
        rec=dict(path=list(path),F=str(F),upper=str(U))
        if F>T:
            gamma=min(gamma,F-T); rec['status']='above'; nodes.append(rec);continue
        if U<T:
            gamma=min(gamma,T-U); rec['status']='below'; nodes.append(rec);continue
        gamma=min(gamma,T-F) # chain may stop at p
        cap=floor(1+2*F/(T-F))
        if cap>MAX_PRIME:raise Limit(f'parent cutoff {cap}')
        # All first new parents q>cap have total tail <=(q+1)/(q-1).
        g=T-F*Q(cap+2,cap)
        assert g>0
        gamma=min(gamma,g)
        children=[]
        for M in sorted(smooth((cap+1)//p)):
            q=M*p-1
            assert p<q<=cap
            if ordinary(q,source):
                children.append(q);stack.append((q,F*Q(q+1,q),path+(q,)))
        rec.update(status='branch',cap=cap,children=children);nodes.append(rec)
    assert gamma>0
    # |F-T| < T/(x-1). Take x-1>=T/gamma.
    x_min=max(grid_min,1+ceil(T/gamma))
    return dict(w=w,source=source,target=str(T),type='gap',gap=str(gamma),x_min=x_min,qpower_min=ceil_log(x_min,B),leaf_cap=leaf_cap,leaf_count=leaf_count,nodes=nodes)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--max-w',type=int,default=128);ap.add_argument('--source',choices=['binary','five','both'],default='both');a=ap.parse_args()
    rows=[]
    for source in (['binary','five'] if a.source=='both' else [a.source]):
        for w in range(1 if source=='binary' else 2,a.max_w+1):
            try: row=gap_certificate(w,source)
            except Limit as ex: row=dict(w=w,source=source,type='incomplete',reason=str(ex))
            rows.append(row)
    print(json.dumps(dict(status='EXACT_ONE_LEAF_GAP_CERTIFICATES',max_w=a.max_w,rows=rows),sort_keys=True,indent=2))
if __name__=='__main__':main()
