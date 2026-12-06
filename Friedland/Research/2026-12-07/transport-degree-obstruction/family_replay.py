"""Exact arithmetic regressions for the all-layout, all-axis model obstruction."""
from fractions import Fraction as Q
from itertools import permutations
from random import Random

def check(k,p,t):
    assert 2<=k and max(5,k+2)<=p<=2*k+1 and (2*k+2-p)*t>k*(p-2)
    b=(k+1)*t;c=k*(b+p-2);r=p*k*t
    assert 5<=p<=b<=c<=(p-1)*(b-1)
    assert r*(p+b+c-2)==p*b*c and r>c
    assert r>(p-2)*b and r<= (p-1)*b
    assert (p-(p-1))*(c-(p-1))-r+(p-1)==c-r<0
    assert (p-2)*(b-2)-r+2<0
    # For the orientation with p groups, first dimension b, third dimension c:
    total_q=p*b-r
    assert total_q==p*t and (k+2)*b>c+total_q
    assert (k+1)*r>k*p*(b-1)+p
    # For the reversed orientation with p groups, any minimum m<=k*t:
    assert c-b+1>p*k and b-k*t==t
    assert t*(c-b+1)-r>0
    # The arithmetic obstruction is independent of group sizes or support topology.
    return (p,b,c,r)

n=0;examples=[]
for k in range(2,60):
    for p in range(max(5,k+2),2*k+2):
        t0=k*(p-2)//(2*k+2-p)+1
        for t in [t0,t0+1,t0+7,10*t0,t0+10000]:
            v=check(k,p,t);n+=1
            if len(examples)<10:examples.append((k,p,t,v))
R=Random(1207)
for _ in range(10000):
    k=R.randrange(2,10**6);p=R.randrange(max(5,k+2),2*k+2);t=k*(p-2)//(2*k+2-p)+1+R.randrange(10**6)
    check(k,p,t);n+=1
print('all-layout/all-axis obstruction arithmetic checks:',n)
print('examples:',examples)
print('Important: model obstruction only; no tensor rank defect inferred.')
