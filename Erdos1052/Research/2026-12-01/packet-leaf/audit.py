#!/usr/bin/env python3
"""Exact regression for the even-a cyclotomic packet leaf obstruction."""
from fractions import Fraction as Q
from math import prod, isqrt
import json

def factor(n):
    out = {}
    for p in range(2, isqrt(n)+1):
        if p*p > n: break
        while n % p == 0:
            out[p] = out.get(p, 0)+1
            n //= p
    if n > 1: out[n] = out.get(n, 0)+1
    return out

def divisors(n):
    ds = [1]
    for p, k in factor(n).items():
        ds = [d*p**j for d in ds for j in range(k+1)]
    return sorted(ds)

def rad(n): return prod(factor(n))
def phi(n): return n*prod(Q(p-1,p) for p in factor(n))
def mu(n):
    f = factor(n)
    return 0 if any(k>1 for k in f.values()) else (-1)**len(f)

def packet(t,d):
    D = int(2**t * phi(d)); c=d//rad(d); alpha=2**t*c; x=2**alpha
    r=prod(Q(1)+Q(1,2**(2**t*k)) if mu(d//k)==1 else
           1/(Q(1)+Q(1,2**(2**t*k))) if mu(d//k)==-1 else Q(1)
           for k in divisors(d))
    S=Q(1,x*(x*x-1)); sign=mu(rad(d)); lead=(1+Q(1,x))**sign
    assert lead*(1-S)<=r<=lead/(1-S)
    q=r*2**D; assert q.denominator==1
    if sign==1:
        assert 1<r<Q(x,x-1)
        assert 2/r>Q(3,2)
    else:
        assert Q(1,2)<r<1
        f=1/r
        assert Q(3*x,3*x-2)<f<Q(x,x-1)
        # all possible leaves with h>alpha except alpha+1 satisfy h>=alpha+3.
        # sum_{odd h>=alpha+3} 2/2^h = 1/(3*x)
        assert 1/(1-Q(1,3*x)) < f
    return int(q), D, c, sign

def strip(n,p):
    v=0
    while n%p==0: n//=p; v+=1
    return n,v

def closure(roots):
    stack=list(roots); seen=set()
    while stack:
        p=stack.pop()
        assert p not in seen, ('repeated supply',p)
        seen.add(p)
        for q,k in factor(p+1).items():
            if q not in (2,5):
                assert k==1
                stack.append(q)
    return seen

def controls(a,e):
    s,t=strip(a,2); assert t>=1
    P5=closure([q for q in factor(5**e+1) if q not in (2,5)])
    allP=set(P5); X=0; pure_neg=[]; pure_pos=[]; allpack=[]
    for d in divisors(s):
        q,D,c,sign=packet(t,d); f=factor(q)
        assert all(k==1 for p,k in f.items() if p!=5)
        P=closure([p for p in f if p!=5]); assert not(allP&P)
        allP |= P
        W=f.get(5,0)+sum(strip(p+1,5)[1] for p in P)
        H=sum(strip(p+1,2)[1] for p in P)
        F=prod(Q(p+1,p) for p in P)
        assert F==Q(2**H*5**W,q)
        X+=W
        if not W:
            if sign==1:
                assert F>Q(3,2); pure_pos.append(d)
            else:
                leaf=2**(2**t*c+1)-1
                assert leaf in P and set(factor(leaf+1))=={2}
                pure_neg.append(c)
        allpack.append([d,q,W,sorted(P)])
    assert len(set(pure_neg))==len(pure_neg)
    assert len(pure_pos)<=int(e%2==0)
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in allP)==2**(a+1)*5**e*prod(allP)
    assert len(divisors(s))<=X+len(divisors(s//rad(s)))+int(e%2==0)
    return dict(a=a,e=e,X=X,packets=allpack,pure_negative_c=pure_neg,pure_positive_d=pure_pos)

def main():
    cases=0; counts={1:0,-1:0}; source_checks=0
    for t in range(1,7):
        qs={}
        for d in range(1,152,2):
            q,D,c,sign=packet(t,d); qs[d]=q; cases+=1; counts[sign]+=1
            # Independently verify full product equals binomial source.
            assert prod(qs[k] for k in divisors(d))==2**(2**t*d)+1
            source_checks+=1
    result=dict(packet_cases=cases,sign_counts=counts,full_source_checks=source_checks,
                controls=[controls(a,e) for a,e in [(2,1),(6,1),(18,4)]])
    print(json.dumps(result,sort_keys=True,indent=2))
if __name__=='__main__': main()
