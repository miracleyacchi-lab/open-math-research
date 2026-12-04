#!/usr/bin/env python3
"""Exact necessary frontier test after removing root-near multiplier-two paths."""
from fractions import Fraction as F
from math import isqrt
import json
import numpy as np
B=26; R=1<<24; XMAX=100; MARGIN=32
MOD=1<<B; N=MOD//4; INF=10000
BASES=(2,3,5,7,11,13,17,19,23,29,31,37)

def log5(p):
    x=(p if p%4==1 else -p)%MOD
    j=0
    for i in range(B-2):
        m=1<<(i+3)
        if pow(5,j,m)!=x%m:j+=1<<i
        assert pow(5,j,m)==x%m
    assert pow(5,j,MOD)==x
    return j

def trial_prime(p):
    return p>=3 and p%2==1 and all(p%d for d in range(3,isqrt(p)+1,2))

def witness(p):
    if p<3 or p%2==0:return 2
    d=p-1;s=0
    while d%2==0:d//=2;s+=1
    for b in BASES:
        if b>=p:continue
        z=pow(b,d,p)
        if z in (1,p-1):continue
        for _ in range(s-1):
            z=z*z%p
            if z==p-1:break
        else:return b
    return None

def smooth_tail():
    s=F(0);w=0
    while 2*5**w<=R+1:
        h=1
        while 2**h*5**w<=R+1:h+=1
        s+=F(4,2**h*5**w);w+=1
    return s+F(5,2*5**w)

def main():
    summary={"B":B,"R":R,"XMAX":XMAX,"margin":MARGIN,"cases":{}}
    S=smooth_tail()
    for parity,forbid in [(2,{7,13}),(4,{79,157,313})]:
        low=[];high=[];rejects=0
        for h in range(1,B):
            for w in range(XMAX+1):
                p=2**h*5**w-1
                if p<=5 or p in forbid or (h+w)%2==0:continue
                ok=trial_prime(p) if p<=R else witness(p) is None
                if not ok:rejects+=1;continue
                (low if p<=R else high).append((p,h,w,log5(p)))
        low.sort();high.sort()
        eps=F(len(low)+1,1<<(MARGIN+1))
        assert 0<eps<F(1,1<<22)
        d=np.full(N,INF,dtype=np.int32);d[0]=0
        for p,h,w,j in high:d=np.minimum(d,np.roll(d,j)+w)
        d0=d.copy()
        # Center charge W is free to take any nonnegative integer <= XMAX.
        for W in range(1,XMAX+1):d=np.minimum(d,np.roll(d0,W)+W)
        a=[1]*(len(low)+1);b=a.copy()
        for i in range(len(low)-1,-1,-1):
            p=low[i][0];a[i]=a[i+1]*(p+1);b[i]=b[i+1]*p
        rows=[]
        for X in range(1,XMAX+1):
            T=F(5**X,1<<((5**X).bit_length()-1))
            sx=min(S,F(5,1<<B)+sum((F(2,p+1) for p,h,w,j in high if w<=X),F(0)))
            L=T*(1-sx)*(1-eps)/(1+F(1,1<<(2*MARGIN)))
            nodes=real=joint=0;best=None;example=None
            stack=[(0,4,3,0,log5(3),0)]
            while stack:
                i,u,v,c,j,mask=stack.pop();nodes+=1
                if c>X or u*T.denominator>=v*T.numerator or u*a[i]*L.denominator<v*b[i]*L.numerator:continue
                if i==len(low):
                    real+=1;cost=c+int(d[(-j)%N]);best=cost if best is None else min(best,cost)
                    if cost<=X:
                        joint+=1
                        if example is None:example=[low[i][0] for i in range(len(low)) if (mask>>i)&1]
                    continue
                p,h,w,s=low[i]
                stack.append((i+1,u,v,c,j,mask));stack.append((i+1,u*(p+1),v*p,c+w,(j+s)%N,mask|(1<<i)))
            rows.append({"X":X,"nodes":nodes,"real":real,"joint":joint,"min_cost":best,"example":example})
        del d,d0
        summary["cases"][str(parity)]={"forbid":sorted(forbid),"optional_low":len(low),"high_retained":len(high),"rejects":rejects,"eps":[eps.numerator,eps.denominator],"max_retained_by_X":[max([3]+[p for p,h,w,j in low+high if w<=X]) for X in range(1,XMAX+1)],"rows":rows}
    print(json.dumps(summary,indent=2))
if __name__=="__main__":main()
