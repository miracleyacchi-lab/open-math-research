#!/usr/bin/env python3
"""Independent generation from empty frontier; integer cross products throughout."""
from math import gcd
from functools import lru_cache
from itertools import combinations
@lru_cache(None)
def possible(n):
    if n<2:return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53):
        if n%p==0:return n==p
    # Different witness set, rejection is mathematically safe even for pseudoprimes.
    d=n-1;s=0
    while d%2==0:d//=2;s+=1
    for a in (2,7,61,325,9375,28178,450775,9780504,1795265022):
        a%=n
        if a==0:continue
        x=pow(a,d,n)
        if x in (1,n-1):continue
        for _ in range(s-1):
            x=pow(x,2,n)
            if x==n-1:break
        else:return False
    return True

def run(r, baseline=None):
    if baseline is None:
        E=2**37;D=2**(r.bit_length()-1)*E;lo=r*(E-1);hi=r*(E+1)
    else:
        assert r==5
        E=2**80; D=4*2**baseline*E; lo=5*(2**baseline+1)*(E-1); hi=5*(2**baseline+1)*E
    name=str(r) if baseline is None else f"5/d={baseline}"
    states={((),0,1,1)};old=1
    for k in (8,12,16,20,24,28,32,36,40,44,48):
        B=2**k;out=set();vis=0;stack=[(old,*s) for s in sorted(states)]
        den=B*(B-1)
        while stack:
            last,R,w,u,v=stack.pop();vis+=1
            z=2*(len(R)+1-w)*B+4*(B-1)
            if u*D*den>=v*lo*(den-z):out.add((R,w,u,v))
            for size in range(len(R)+1):
                for J in combinations(R,size):
                    P=1
                    for p in J:P*=p
                    rest=tuple(p for p in R if p not in J)
                    for ww in range(2-w):
                        c=P*r**ww*2
                        while c<=last+1:c*=2
                        while c<=B+1:
                            p=c-1
                            if p!=r and u*c*D<hi*v*p and possible(p):
                                x=u*c;y=v*p;g=gcd(x,y)
                                stack.append((p,tuple(sorted(rest+(p,))),w+ww,x//g,y//g))
                            c*=2
        print(name,'Bexp',k,'visits',vis,'survivors',len(out))
        states=out;old=B
        if not states:break
    assert not states
if __name__=='__main__':
    for r in (3,5):run(r)
    for d in range(2,37):run(5,d)
    B=2**43
    assert 2*(86*B+4*(B-1))*2**35 < B*(B-1)
    assert 2*2**(43*43)<2**1851
    assert 32*17<64*9
    print('PASS')
