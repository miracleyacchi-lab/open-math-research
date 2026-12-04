#!/usr/bin/env python3
"""Exact relaxed frontier with arbitrary-depth attachments. Retain high probable primes."""
import json
from fractions import Fraction as F
from math import isqrt
from collections import defaultdict
import numpy as np
B,K,R,XMAX=26,20,2**24,51
MOD=1<<B; N=MOD//4
FORBID={79,157,313}; BASES=(2,3,5,7,11,13,17,19,23,29,31,37)
def prime(n):
    return n>=2 and (n==2 or (n%2==1 and all(n%d for d in range(3,isqrt(n)+1,2))))
def witness(n):
    d=n-1;s=0
    while d%2==0:d//=2;s+=1
    for b in BASES:
        if b>=n:continue
        x=pow(b,d,n)
        if x in (1,n-1):continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1:break
        else:return b
    return None
def log5(p):
    x=(p if p%4==1 else -p)%MOD;j=0
    for i in range(B-2):
        m=1<<(i+3)
        if pow(5,j,m)!=x%m:j+=1<<i
        assert pow(5,j,m)==x%m
    assert pow(5,j,MOD)==x
    return j
def main():
    low=[];high=[];reject=0
    for h in range(1,B):
        for w in range(XMAX+1):
            p=(1<<h)*5**w-1
            if p<=5 or p in FORBID or (h+w)%2==0:continue
            if p<=R:
                if prime(p):low.append((p,h,w,log5(p)))
                else:reject+=1
            elif witness(p) is None:high.append((p,h,w,log5(p)))
            else:reject+=1
    low.sort();high.sort()
    assert all(not prime(2**h-1) for h in range(21,25))
    d=np.full(N,10000,dtype=np.int32);d[0]=0
    for p,h,w,j in high:d=np.minimum(d,np.roll(d,j)+w)
    d0=d.copy()
    for w in range(1,XMAX+1):d=np.minimum(d,np.roll(d0,w)+w)
    del d0
    suffix=[F(1)]*(len(low)+1)
    for i in range(len(low)-1,-1,-1):suffix[i]=suffix[i+1]*F(low[i][0]+1,low[i][0])
    groups=defaultdict(list);rows=[]
    for X in range(1,XMAX+1):
        T=F(5**X,1<<((5**X).bit_length()-1))
        SX=F(5,1<<B)+sum((F(2,p+1) for p,h,w,j in high if w<=X),F(0))
        HH=sum((F(1,i) for i in range(1,X+1)),F(0))
        assert 0<SX<1 and HH<2**(K+2)
        L=T*(1-SX)*(1-HH/2**(K+2))/(1+F(1,2**(2*K)))
        row={'X':X,'nodes':0,'real_candidates':0,'zero_residue_candidates':0,'min_zero_cost':None,'minimum_abs_log':None,'minimum_positive_log':None,'minimum_negative_log_magnitude':None,'max_log_v2':None}
        def visit(i,f,c,j):
            row['nodes']+=1
            if c>X or f>=T or f*suffix[i]<L:return
            if i==len(low):
                row['real_candidates']+=1;r=(-j)%N;cost=c+int(d[r])
                if row['min_zero_cost'] is None or cost<row['min_zero_cost']:row['min_zero_cost']=cost
                if cost<=X:row['zero_residue_candidates']+=1
                groups[X-c].append((X-1,r));return
            p,h,w,l=low[i]
            visit(i+1,f,c,j);visit(i+1,f*F(p+1,p),c+w,(j+l)%N)
        visit(0,F(4,3),0,log5(3));rows.append(row)
    for budget,queries in sorted(groups.items()):
        allowed=np.flatnonzero(d<=budget)
        assert len(allowed)>0
        targets=np.array([r for _,r in queries],dtype=np.int64)
        ix=np.searchsorted(allowed,targets,side='left')
        neg=(allowed[ix%len(allowed)]-targets)%N
        pos=(targets-allowed[(ix-1)%len(allowed)])%N
        masks=[]
        for k in range(1,B-1):
            mask=np.zeros(1<<k,dtype=np.bool_);mask[allowed&((1<<k)-1)]=True;masks.append(mask)
        for i,(ri,r) in enumerate(queries):
            row=rows[ri]
            for key,val in [('minimum_abs_log',min(int(pos[i]),int(neg[i]))),('minimum_positive_log',int(pos[i])),('minimum_negative_log_magnitude',int(neg[i]))]:
                if row[key] is None or val<row[key]:row[key]=val
            v=0
            for k,mask in enumerate(masks,1):
                if mask[r&((1<<k)-1)]:v=k
                else:break
            if row['max_log_v2'] is None or v>row['max_log_v2']:row['max_log_v2']=v
    assert not any(r['zero_residue_candidates'] for r in rows)
    return {'status':'PASS','B':B,'K':K,'R':R,'XMAX':XMAX,'low_count':len(low),'high_count':len(high),'composite_rejections':reject,'nodes':sum(r['nodes'] for r in rows),'real_candidates':sum(r['real_candidates'] for r in rows),'rows':rows,'scope':'Exact relaxed numerical frontier under all depth>=2 leaves >R; nonleaf-child aggregate logarithm unrestricted for distance calculation; not full H2 solutions.'}
if __name__=='__main__':print(json.dumps(main(),indent=2))
