from fractions import Fraction as F
from itertools import product
from math import isqrt

def upper(a,b,q,num,den):
    assert a**den*q**num>b**den
upper(119,200,2,3,4);upper(3,10,5,3,4)
x,y=F(119,200),F(3,10)
a,b,c=F(68,100),F(241,1000),F(272,1000)
assert F(8,7)*x==a and F(8,7)*x**3<b
assert (x*y*y+x*x*y)/((1-x*x)*(1-y*y))<c
q=[[a,b,0,c],[0,0,a,c],[0,0,b,c],[b,a,0,c]];v=[100,39,27,72]
for row,z in zip(q,v):assert sum(t*u for t,u in zip(row,v))<=F(49,50)*z
print('five matrix rows: 4 PASS')
upper(11,20,2,7,8);upper(1,4,5,7,8);upper(1,5,7,7,8)
x,y=F(11,20),F(1,4)
assert (x+x*x*y)/((1-x*x)*(1-y*y))<F(99,100)
assert x/((1-x*x)*F(4,5))<F(99,100)
print('other single source alphabet: 2 PASS')
upper(253,500,2,63,64);upper(17,50,3,63,64)
x,y=F(253,500),F(17,50)
states=list(product(range(1,4),range(1,6)))
v=[2020,1962,2228,1357,2298,2306,1573,2193,1495,1966,1463,1000,1422,1443,1688]
assert all(pow(b,12,r)==1 for b in (2,3) for r in (5,7))
q=[[F(0) for _ in states] for _ in states]
for h,w in product(range(1,13),range(12)):
    m=2**h*3**w;z=x**h*y**w/((1-x**12)*(1-y**12))
    for i,(a,b) in enumerate(states):
        dst=((m*a-1)%5,(m*b-1)%7)
        if dst in states:q[i][states.index(dst)]+=z
for row,z in zip(q,v):assert sum(t*u for t,u in zip(row,v))<=F(49,50)*z
assert x/((1-x)*(1-y))<2
assert 1+2*F(max(v),min(v))*50<240
print('three matrix rows: 15 PASS')
t=0;costs=[d for d in range(1,101) for _ in range(d)]
for L,d in enumerate(costs,1):
    t+=d;assert (4*t)**2>=L**3
print('distinct-leaf minimum-sum controls:',len(costs),'PASS')
