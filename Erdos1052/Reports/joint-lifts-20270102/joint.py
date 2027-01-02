"""Exact lower bounds for a common odd-exponent parent. Standard library."""
from functools import cache
from math import prod
if not __debug__:
    raise RuntimeError("enable assertions")

@cache
def roots(q,b):
    if b==0:
        return (0,)
    m=q
    r=[x for x in range(q) if pow(x,15,q)==q-1]
    assert len(r)==15
    for _ in range(1,b):
        r=[x+m*(-((x**15+1)//m)*pow(15*x**14,-1,q)%q) for x in r]
        m*=q
    assert len(set(r))==15 and all(0<x<m and pow(x,15,m)==m-1 for x in r)
    return tuple(r)

@cache
def bound(i,j):
    a,b=31**i,61**j
    t=a*b
    best=None
    for x in roots(31,i):
        for y in roots(61,j):
            u=x+a*((y-x)*pow(a,-1,b)%b)
            p=u+t*((1-u)*pow(t,-1,6)%6)
            if p<=4096:
                p+=6*t*((4096-p)//(6*t)+1)
            assert p%6==1 and (pow(p,15,t)+1)%t==0
            if best is None or p<best: best=p
    return best

for tag,i,j in [('I',28,12),('II',32,15),('III',27,12)]:
    print(tag,'minimum integer with zero lifts',bound(i,j))
    print('max total lifts, floor(log2 lower bound)')
    for s in [0,1,2,4,8,12,16,20,24,28,32]:
        if s>i+j: continue
        z=min(bound(i-x,j-s+x) for x in range(max(0,s-j),min(i,s)+1))
        print(s,z.bit_length()-1)
print("OK")
