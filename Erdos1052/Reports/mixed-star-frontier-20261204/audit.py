#!/usr/bin/env python3
"""Exact necessary-condition test for arbitrary-depth-one binary stars.
Reject high candidate labels only with a verifiable strong MR compositeness witness.
All remaining high labels are allowed, even if composite. No bounded h assumption.
"""
from fractions import Fraction as Q
from math import isqrt
import json, numpy as np
B=26; K=20; R=2**24; XMAX=51
MOD=1<<B; N=MOD//4; INF=10000
FORBID={79,157,313}

def trial_prime(n):
    if n<2:return False
    if n%2==0:return n==2
    return all(n%d for d in range(3,isqrt(n)+1,2))

def witness(n):
    if n<2:return 1
    if n in (2,3):return None
    if n%2==0:return 2
    d=n-1;s=0
    while d%2==0:d//=2;s+=1
    for b in (2,3,5,7,11,13,17,19,23,29,31,37):
        if b>=n:continue
        z=pow(b,d,n)
        if z in (1,n-1):continue
        for _ in range(s-1):
            z=z*z%n
            if z==n-1:break
        else:return b
    return None

def signnorm(p):return (p if p%4==1 else -p)%MOD

def main():
    logs=np.empty(N,dtype=np.int32); z=1
    for i in range(N):
        logs[z//4]=i;z=z*5%MOD
    assert z==1
    def log(p):return int(logs[signnorm(p)//4])
    assert all(pow(5,log(p),MOD)==signnorm(p) for p in [3,7,19,31,127])
    low=[];high=[];rejects=0
    for h in range(1,B):
        for w in range(XMAX+1):
            p=2**h*5**w-1
            if p<=5 or p in FORBID or (h+w)%2!=1:continue
            if p<=R:
                if trial_prime(p):low.append((p,h,w,log(p)))
                else:rejects+=1
            else:
                if witness(p) is None:high.append((p,h,w,log(p)))
                else:rejects+=1
    low.sort(); high.sort()
    # Every low leaf has h<B since R<2^B-1.
    # DP minimizes high leaf charge at each normalized log. Retaining composite
    # candidates and ignoring the sign parity and tree assignment are relaxations.
    d=np.full(N,INF,dtype=np.int32);d[0]=0
    for p,h,w,j in high:
        d=np.minimum(d,np.roll(d,j)+w)
    d0=d.copy()
    for W in range(1,XMAX+1):d=np.minimum(d,np.roll(d0,W)+W)
    # Exact upper bound on sum 2/(p+1) over ALL smooth labels > R.
    # Sum in h for each w, then geometric w-tail after 2*5^w>R+1.
    S=Q(0);w=0
    while 2*5**w<=R+1:
        h=1
        while 2**h*5**w<=R+1:h+=1
        S+=Q(2**2,2**h*5**w);w+=1
    S+=Q(5,2*5**w) # sum_{h>=1,w>=w0} 2/(2^h 5^w)
    assert 0<S<1
    suffix=[Q(1)]*(len(low)+1)
    for i in range(len(low)-1,-1,-1):suffix[i]=suffix[i+1]*Q(low[i][0]+1,low[i][0])
    results=[]
    for X in range(1,XMAX+1):
        Y=(5**X).bit_length()-1; T=Q(5**X,2**Y)
        SX=min(S,Q(5,2**B)+sum((Q(2,p+1) for p,h,w,j in high if w<=X),Q(0)))
        L=T*(1-SX)*(1-sum((Q(1,i) for i in range(1,X+1)),Q(0))/2**(K+2))/(1+Q(1,2**(2*K)))
        count=[0,0,0]; best=None
        def dfs(i,f,charge,j,mask):
            nonlocal best
            count[0]+=1
            if charge>X or f>=T or f*suffix[i]<L:return
            if i==len(low):
                count[1]+=1
                cost=charge+int(d[(-j)%N])
                if best is None or cost<best[0]:best=(cost,mask)
                if cost<=X:count[2]+=1
                return
            p,h,w,s=low[i]
            dfs(i+1,f,charge,j,mask)
            dfs(i+1,f*Q(p+1,p),charge+w,(j+s)%N,mask|(1<<i))
        dfs(0,Q(4,3),0,log(3),0)
        results.append({'X':X,'tail':[SX.numerator,SX.denominator],'nodes':count[0],'real_candidates':count[1],'joint_candidates':count[2], 'min_cost':None if best is None else best[0], 'best_low':None if best is None else [p for i,(p,h,w,j) in enumerate(low) if best[1]>>i&1]})
    print(json.dumps({'B':B,'K':K,'R':R,'XMAX':XMAX,'low':low,'high_count':len(high),'composite_rejections':rejects,'S':[S.numerator,S.denominator],'results':results},indent=2))
if __name__=='__main__':main()
