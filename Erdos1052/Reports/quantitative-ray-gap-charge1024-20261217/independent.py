from fractions import Fraction as Q
from math import isqrt
from functools import lru_cache
from collections import deque

@lru_cache(None)
def prime(n):
    if n<2:return False
    if n%2==0:return n==2
    if n%3==0:return n==3
    d=5
    while d*d<=n:
        if n%d==0 or n%(d+2)==0:return False
        d+=6
    return True

# Generate smooth multipliers satisfying monotone predicate, no floor cutoff.
def allowed(w,ok):
    b=2
    for j in range(w+1):
        if not ok(b):break
        k=b
        while ok(k):
            yield k,j
            k*=2
        b*=5

# Existence of a chain with abundance in [lo,hi]. For interval exclusions,
# permit ANY charge <=w; for exact hits require charge exactly w.
# Direct product BFS; no distance calculation or quotient-root factorization.
def hit(lo,hi,w,exact=False):
    assert 1<lo<=hi
    todo=deque()
    for d,j in allowed(w,lambda d:Q(d,d-2)>=lo if d>2 else True):
        x=d-1
        if x>=3 and x!=5 and prime(x):todo.append((x,Q(x+1,x),j,(x,)))
    while todo:
        x,P,j,seen=todo.popleft()
        if P>hi:continue
        if P>=lo:
            if not exact or j==w:return True
            continue # exact lo=hi; extension strictly increases abundance
        if P*x/(x-1)<lo:continue
        for k,v in allowed(w-j,lambda k:P*k*x/(k*x-2)>=lo):
            y=k*x-1
            if y!=5 and y not in seen and prime(y):
                todo.append((y,P*Q(y+1,y),j+v,seen+(y,)))
    return False

def scan(W):
    checked=0
    for w in range(1,W+1):
        p=5**w
        # independently obtain every dyadic V in (2/3,2)
        for b in range(p.bit_length()-1,p.bit_length()+2):
            V=Q(p,2**b)
            if not Q(2,3)<V<2:continue
            if V>=Q(32,21):continue
            # Verify global cutoffs independently rather than assuming them.
            if V>1:
                assert not hit(V,V*(1+Q(1,2**30)),w), (w,V,'large m')
            else:
                assert V*(1+Q(1,2**30))<=1,(w,V,'small V')
            for m in range(1,30):
                R=V*(1+Q(1,2**m))
                if R<=1:continue
                low=R/(1+Q(1,2**(3*m)))
                if low>=Q(32,21):continue
                assert not hit(R/(1+Q(1,2**(33*m))),R,w),(w,V,m,'large t')
                for t in range(3,32,2):
                    if t%5==0:continue
                    F=R/(1+Q(1,2**(m*t)))
                    if not 1<F<Q(32,21):continue
                    assert not hit(F,F,w,True),(w,V,m,t,'hit')
                    checked+=1
        if w%128==0:print(w,checked,flush=True)
    print('PASS',W,checked)
if __name__=='__main__':
    import sys
    scan(int(sys.argv[1]) if len(sys.argv)>1 else 1024)
