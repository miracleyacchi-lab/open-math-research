"""Pure-forest separation and a small-exponent check. No external inputs."""
from fractions import Fraction as F
from math import gcd,prod,isqrt
from functools import lru_cache
if not __debug__:raise RuntimeError("enable assertions")
def subsets(R):
    b=[((),1)]
    for u in R:b+=[(c+(u,),v*u) for c,v in b]
    return b
@lru_cache(None)
def possible(n):
    assert 1<n<2**47 and n%2==1
    for p in range(3,100,2):
        if n%p==0:
            while n%p==0:n//=p
            return n==1
    if all(pow(a,n-1,n)==1 for a in (2,3,5,7,11)):return True
    # Every surviving prime power with exponent >=2 has base at least 101.
    for e in (2,3,5,7):
        lo=1;hi=1<<((n.bit_length()+e-1)//e)
        while hi-lo>1:
            t=(lo+hi)//2
            if t**e<=n:lo=t
            else:hi=t
        if lo**e==n:return True
    return False
def visit(vals,R,score,start,B):
    yield vals,R,score
    for I,b in subsets(R):
        t=b*2
        while t-1<=start:t*=2
        while t-1<=B:
            x=t-1
            if possible(x) and all(gcd(x,y)==1 for y in vals):
                T=tuple(r for r in R if r not in I)+(x,)
                yield from visit(vals+(x,),T,score*F(t,x),x,B)
            t*=2
def certify():
    old=[((),(),F(1))]
    for m in range(4,47):
        B=1<<m
        low=B//2 if m>4 else 1
        candidates=[]
        total=0;gap=F(1)
        for row in old:
            for v,R,H in visit(*row,low,B):
                total+=1
                if H>=2:continue
                d=1-H/2-F(2*len(R)+4,B)
                gap=min(gap,d)
                if d<=F(28,10**12):candidates.append((v,R,H))
        print('m',m,total,len(candidates),'gap_floor_1e15',gap*10**15//1)
        old=candidates
        if not old:break
    assert not old
def odd_parts(t):
    while t%2==0:t//=2
    p=3
    while p*p<=t:
        v=1
        while t%p==0:t//=p;v*=p
        if v>1:yield p,v
        p+=2
    if t>1:yield t,t
def no_split():
    answers=[]
    for a in range(1,36):
        d={2:2**a};stack=[2**a];valid=True
        while stack and valid:
            t=stack.pop()
            for p,x in odd_parts(t+1):
                if p in d:valid=False;break
                d[p]=x;stack.append(x)
        if valid:
            n=prod(d.values())
            if prod(t+1 for t in d.values())==2*n:answers.append(n)
    assert answers==[6,60,87360]
    assert F(1,2**36)<F(28,10**12)
    print("no split",answers)
if __name__=='__main__':certify();no_split()
