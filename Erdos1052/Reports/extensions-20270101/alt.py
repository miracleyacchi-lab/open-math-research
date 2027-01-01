"""Exact even-exponent extension ratios. Run with assertions enabled."""
from math import gcd,prod
from functools import lru_cache
from sympy import factorint
@lru_cache(None)
def factors(n):
    f=tuple((int(p),int(e)) for p,e in factorint(n).items())
    assert prod(p**e for p,e in f)==n
    for p,e in f:
        assert p>=2 and e>=1
        if p==2:continue
        for q,_ in factors(p-1):
            assert any(pow(a,p-1,p)==1 and gcd(pow(a,(p-1)//q,p)-1,p)==1 for a in range(2,min(p,1000)))
    return f

def divisors(n):
    v=[1]
    for p,e in factors(n):
        v=[x*p**j for x in v for j in range(e+1)]
    return v
def pp(t):
    return t>1 and t%2==1 and len(factors(t))==1

def solve(a,b):
    def rec(A,B,last,m):
        g=gcd(A,B)
        A//=g
        B//=g
        if A==B:
            yield m
            return
        if A>B or B%2 or gcd(A,m)>1:return
        h=(B&-B).bit_length()-1
        D=B-A
        if len(factors(A))>h:return
        if D==1 and A>last and pp(A):yield m*A
        if h<2:return
        if h==2:
            if len(factors(A))==2:
                for p,e in factors(A):
                    x=p**e
                    while D*x<3*A:
                        if x>last and D*x>A:
                            y,r=divmod(A*(x+1),D*x-A)
                            if not r and x<y and gcd(x,y)==gcd(m,x*y)==1 and pp(y):yield m*x*y
                        x*=p
                return
            for z in divisors(A*B):
                w=A*B//z
                if z>=w or (z+A)%D or (w+A)%D:continue
                x,y=(z+A)//D,(w+A)//D
                if any(x%(p**e) and y%(p**e) for p,e in factors(A)):continue
                if x>last and gcd(x,y)==gcd(m,x*y)==1 and pp(x) and pp(y):yield m*x*y
            return
        lo=max(last+1,A//D+1)
        for x in range(lo|1,h*B//D+1,2):
            if A*(x+1)**h<B*x**h:break
            if gcd(x,m)==1 and (x+1)%(2**h) and pp(x):
                yield from rec(A*(x+1),B*x,x,m*x)
    A,B=2**b+1,2**(b-a)*(2**a+1)
    ans=list(rec(A,B,2**a,1))
    for m in ans:
        assert A*prod(p**e+1 for p,e in factors(m))==B*m
    return ans
if __name__=='__main__':
    for d,top in [(1,96),(2,96),(3,10),(4,9),(5,9),(6,6)]:
        good=[]
        for a in range(1,top+1):
            for m in solve(a,a+d):good.append((a,a+d,m,factors(m)))
        print(d,top,good,flush=True)
