#!/usr/bin/env python3
"""Tiny exact arithmetic witness for a SAME-remainder envelope, not GridSpan."""
from math import gcd
def data(a,b,t):
    l=a+b-2
    e=a*b*l//(2*l+t)
    r=a*b-e
    m,h=divmod(r,a)
    d=2*m-b
    return h,d,(m+d,b-1,m+t-2*d+a-3)
a=25
anchor=(219,229)
h,_,_=data(a,*anchor)
near=[]
for b in range(216,223):
    for t in range(220,237):
        if t<=a+b-8 and data(a,b,t)[0]==h:
            near.append((b,t))
cent=a-gcd(a,h)
def test(points):
    vs=[data(a,b,t)[2] for b,t in points]
    D0=min(data(a,b,t)[1] for b,t in points)
    lo=tuple(map(min,zip(*vs)));hi=tuple(map(max,zip(*vs)))
    us=[a-1-(j*h)%a for j in range(3)]
    hi_scores=[]
    for u in us:
      zz=[2*((u+j*h)%a)-cent for j in range(3)]
      hi_scores.append(sum(max(k*l,k*h1) for k,l,h1 in zip(zz,lo,hi))+8*a)
    return D0,lo,hi,us,hi_scores,2*D0*(D0-a)
for k in near:
    if k==anchor:continue
    ans=test((anchor,k))
    if max(ans[4])<ans[5]:
        print('anchor',anchor,data(a,*anchor),'other',k,data(a,*k),'D0 lo hi peaks upper rhs',ans)
        break
else: print('No two-point witness in bounded smoke window')
