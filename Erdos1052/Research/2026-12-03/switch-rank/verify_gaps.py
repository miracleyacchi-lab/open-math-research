#!/usr/bin/env python3
"""Independent BFS: prime sieve, ordinary-factor index, exact products."""
from fractions import Fraction as F
from collections import defaultdict,deque
from bisect import bisect_right
from math import isqrt,prod
import json
rows=json.load(open('gaps.json'));closed=[r for r in rows if r['status']=='CLOSED'];cap=max(r['max_bound'] for r in closed)
sieve=bytearray(b'\1')*(cap+1);sieve[:2]=b'\0\0'
for p in range(2,isqrt(cap)+1):
    if sieve[p]:sieve[p*p:cap+1:p]=b'\0'*((cap-p*p)//p+1)
idx=defaultdict(list)
for p in range(3,cap+1,2):
    if p==5 or not sieve[p]:continue
    d=p+1
    while d%2==0:d//=2
    while d%5==0:d//=5
    idx[d].append(p)

def replay(T,J):
    Q=deque([(1,(),F(1),False,0)]);count=edges=hi_max=0;label=1;mingap=T-1
    while Q:
        last,R,F0,unary,budget=Q.popleft();count+=1;label=max(label,last)
        g=T-F0;mingap=min(mingap,g);u=4*T*J/g;hi=u.numerator//u.denominator+1;hi_max=max(hi,hi_max);assert hi<=cap
        ds=[1]
        for p in R:ds.extend([p*d for d in ds])
        for d in ds:
            current_unary=d in R
            cost=int(d==1)+int(unary and current_unary and d!=last)
            if budget+cost>J:continue
            vals=idx[d]
            for p in vals[bisect_right(vals,last):bisect_right(vals,hi)]:
                F1=F0*F(p+1,p)
                if F1>=T:continue
                RR=tuple(sorted([q for q in R if d%q]+[p]))
                Q.append((p,RR,F1,current_unary,budget+cost));edges+=1
    return dict(nodes=count,edges=edges,max_label=label,max_bound=hi_max,delta=str(mingap/2))

def upper_a(delta):
    # e>=41 => F>=2/((1+2^-a)(1+5^-41)).  The RHS increases in a.
    a=0
    while 2-F(2)/((1+F(1,2**a))*(1+F(1,5**41)))>=delta:
        a+=1
        assert a<10000
    return a-1
out=[]
for r in closed:
    d=replay(F(r['T']),r['J']);assert all(r[k]==v for k,v in d.items())
    if r['T']=='2':d['a_upper_e_ge_41']=upper_a(F(d['delta']))
    out.append(dict(T=r['T'],J=r['J'],**d))
print(json.dumps(dict(status='ALL_CLOSED_RUN_GAPS_MATCH',sieve_cap=cap,closed=len(closed),open=len(rows)-len(closed),results=out),indent=2))
