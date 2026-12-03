#!/usr/bin/env python3
"""Exact arithmetic audit of least-descendant-leaf path envelopes.
No prime or exponent cutoff on the theorem's actual forest.
"""
from fractions import Fraction as F
from math import isqrt, prod
import json
B=100_000
r=lambda p:F(p+1,p)
k=lambda p:F(p+1,p-1)
A=lambda p:1+F(1,7*(p-1))
# A failed potential unary step must be composite (explicit factors).
factors={55:5,25:5,247:13,121:11,973:7,3895:5,253:11,1015:5,295:5,145:5,583:11,793:13,3175:5,511:7,2047:23}
for n,d in factors.items(): assert 1<d<n and n%d==0
# For least leaf ell, a branching parent of p has multiplier >= 2*(ell+2).
# Verify each claimed lower bound on the first parent in a case;
# all unary multipliers smaller than the claimed bound are either the
# designated continuation (excluded in that case) or proved composite.
rows=[(7,7,125,{13}),(7,13,233,{103}),(31,31,619,{61}),(31,61,1219,{487}),(31,487,9739,set()),(127,127,2539,set()),(19,19,151,{37}),(19,37,739,{73}),(19,73,1459,set()),(199,199,1591,{397}),(199,397,7939,set()),(499,499,3991,{997}),(499,997,7975,{1993}),(79,79,631,{157}),(79,157,1255,{313})]
checks=0
for ell,p,L,excluded in rows:
    assert 2*(ell+2)*p-1>=L
    h=1
    while 2**h*p-1<L:
        t=0
        while 2**h*5**t*p-1<L:
            if (h+t)%2:
                q=2**h*5**t*p-1
                assert q in excluded or q in factors,(ell,p,L,q)
                checks+=1
            t+=1
        h+=1
C7=max(r(7)*k(125),r(7)*r(13)*k(233),F(128,103)*A(103))
C31=max(r(31)*k(619),r(31)*r(61)*k(1219),r(31)*r(61)*r(487)*k(9739))
C127=r(127)*k(2539)
C19=max(r(19)*k(151),r(19)*r(37)*k(739),r(19)*r(37)*r(73)*k(1459))
C199=max(r(199)*k(1591),r(199)*r(397)*k(7939))
C499=max(r(499)*k(3991),r(499)*r(997)*k(7975),r(499)*r(997)*r(1993)*A(1993))
C79=max(r(79)*k(631),r(79)*r(157)*k(1255),F(320,313)*A(313))
U=C7*C31*C127*F(3072,3071)
# All mixed terminal primes <= B. Exact trial division.
ps=[];grid=0;t=1
while 2*5**t<=B+1:
    h=1
    while 2**h*5**t<=B+1:
        if (h+t)%2:
            p=2**h*5**t-1;grid+=1
            if p>5 and all(p%d for d in range(2,isqrt(p)+1)):ps.append(p)
        h+=1
    t+=1
ps.sort()
assert ps==[19,79,199,499,1249,1279,1999,4999,5119,12799,20479,31249,49999,51199,79999,81919]
# Exact tail via t-major geometric sum (t>=1,h>=1,h+t odd).
S=F(0);T=1
while 2*5**T<=B+1:
    h=1 if T%2==0 else 2
    while 2**h*5**T<=B+1:h+=2
    S+=F(8,3*2**h*5**T);T+=1
for t in (T,T+1):
    h=1 if t%2==0 else 2
    S+=F(8,3*2**h*5**t)*F(25,24)
# Independent h-major geometric sum.
S2=F(0);H=1
while 2**H*5<=B+1:
    t=1 if H%2==0 else 2
    while 2**H*5**t<=B+1:t+=2
    S2+=F(2,2**H*5**t)*F(25,24);H+=1
for h in (H,H+1):
    t=1 if h%2==0 else 2
    S2+=F(2,2**h*5**t)*F(25,24)*F(4,3)
assert S==S2==F(112247,1152000000)
C={19:C19,79:C79,199:C199,499:C499}
K=F(2**21+2,2**21+1)
R=lambda a:F(2**(a+1),2**a+1)*F(5**41,5**41+1)
res={}
for name,base,pool in [('odd_e',F(4,3),ps),('high_dyadic_e4',F(4,3)*F(320,313)*K,[p for p in ps if p!=79])]:
    weights=sorted([(C.get(p,k(p)),p) for p in pool],reverse=True)
    cap_rows=[]
    for m in range(len(weights)+1):
        v=base*U*prod(w for w,p in weights[:m])/(1-S)
        cap=next((a-1 for a in range(1,80) if v<R(a)),None)
        cap_rows.append(dict(m=m,upper=str(v),a_cap=cap,largest_leaves=[p for w,p in weights[:m]]))
    # With no count condition, classify all finite leaf sets by an upper bound < R(14,41).
    # This is a diagnostic for the relaxation; no claims about genuine solution counts.
    W=base*U/(1-S)
    viable=[]
    def visit(i,prod_,used):
        if i==len(weights):
            if W*prod_>=R(14):viable.append(tuple(sorted(used)))
            return
        w,p=weights[i];visit(i+1,prod_,used);visit(i+1,prod_*w,used+[p])
    visit(0,F(1),[])
    res[name]=dict(caps=cap_rows,all_subset_count=2**len(weights),relaxed_survivor_count=len(viable),common_leaves=sorted(set.intersection(*map(set,viable))) if viable else [],minimum_low_leaves=min(map(len,viable)) if viable else None)
assert res['odd_e']['caps'][4]['a_cap']==10
assert res['high_dyadic_e4']['caps'][3]['a_cap']==9
print(json.dumps(dict(status='LEAST_LEAF_EXACT_CAPS_REPRODUCED',first_parent_rows=len(rows),low_multiplier_checks=checks,compositeness_witnesses=len(factors),mixed_grid_rows=grid,pure_path_upper=str(U),path_caps={str(p):str(v) for p,v in [(7,C7),(31,C31),(127,C127),(19,C19),(79,C79),(199,C199),(499,C499)]},mixed_tail=str(S),low_mixed_primes=ps,branches=res),indent=2,sort_keys=True))
