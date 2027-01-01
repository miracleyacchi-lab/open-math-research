"""Exact completion check for small even cores. Python 3, SymPy for factor proposals, Lucas certificates."""
from math import gcd, prod
from functools import lru_cache

from sympy import factorint

@lru_cache(50000)
def prime(p):
    if p==2:
        return True
    for q,_ in factor(p-1):
        for b in range(2,min(500,p)):
            if pow(b,p-1,p)==1 and gcd(pow(b,(p-1)//q,p)-1,p)==1:
                break
        else:
            raise ValueError("Lucas certificate not found")
    return True

@lru_cache(50000)
def factor(n):
    f = tuple((int(p),int(e)) for p,e in factorint(n).items())
    if prod(p**e for p,e in f)!=n or not all(p>=2 and e>0 and prime(p) for p,e in f):
        raise ValueError("bad factorization")
    return f

def sigma(n):
    return prod(p**e+1 for p,e in factor(n))

def divisors(n):
    ds = [1]
    for p,e in factor(n):
        ds = [d*p**i for d in ds for i in range(e+1)]
    return ds

def solve(core, use_pairs=True):
    assert core>0 and core%2==0
    nodes = 0
    def visit(m,A,B,last):
        nonlocal nodes
        nodes += 1

        g = gcd(A,B)
        A,B = A//g,B//g
        if A==B:
            yield m
            return
        if A>B or gcd(m,A)>1 or B%2:
            return
        h = (B & -B).bit_length()-1
        d = B-A
        if A != 1 and A<=last:
            # At h=1 only the terminal t=A is possible.
            if h==1:
                return
        if A*(last+2)**h < B*(last+1)**h:
            return
        if len(factor(A))>h:
            return
        # Upper envelope on all remaining factors after the sorted prefix
        floor=max(last+1,(A+d-1)//d)
        def enough(bound):
            lhs,rhs=A,B
            for p,e in factor(A):
                v=p**e
                while v<bound:
                    v*=p
                for _ in range(8):
                    if gcd(m,(v+1)//gcd(B,v+1))==1 and (v+1)%(1<<(h-len(factor(A))+2)):
                        break
                    v*=p
                lhs*=v+1
                rhs*=v
            s=h-len(factor(A))
            return lhs*(bound+1)**s>=rhs*bound**s
        if not enough(floor):
            return
        if h<=2 and use_pairs:
            if d==1 and A>last and len(factor(A))==1:
                yield m*A
            if h==2:
                for z in divisors(A*B):
                    if z*z>=A*B or (z+A)%d or (A*B//z+A)%d:
                        continue
                    x,y=(z+A)//d,(A*B//z+A)//d
                    if (x>last and gcd(m,x*y)==gcd(x,y)==1 and
                        len(factor(x))==len(factor(y))==1):
                        yield m*x*y
            return
        if h==1:
            if d==1 and A>last and len(factor(A))==1:
                yield m*A
            return
        t = max(last+1, (A+d-1)//d)
        t |= 1
        if len(factor(A))==h:
            for p,e in factor(A):
                if p%4==3 and e%2:
                    e+=1
                x=p**e
                jump=p if p%4==1 else p*p
                while A*(x+1)**h>=B*x**h:
                    if x>=t:
                        yield from visit(m*x,A*(x+1),B*x,x)
                    x*=jump
            return
        if len(factor(A))+1==h and h*B//d>t+200:
            # One free base at most. For a free t, t+1 divides B times
            # a product of powers of the forced bases (t cannot divide t+1).
            cap=h*B//d
            for p,e in factor(A):
                x=p**e
                while x<=cap:
                    if x>=t and A*(x+1)**h>=B*x**h:
                        yield from visit(m*x,A*(x+1),B*x,x)
                    x*=p
            def products(i,val):
                if i==len(factor(A)):
                    yield val
                    return
                p=factor(A)[i][0]
                while val<=cap+1:
                    yield from products(i+1,val)
                    val*=p
            for div in divisors(B):
                if div%2 or div%8==0 or div>cap+1:
                    continue
                for z in products(0,div):
                    x=z-1
                    if (x>=t and gcd(x,m*A)==1 and A*(x+1)**h>=B*x**h
                            and len(factor(x))==1):
                        yield from visit(m*x,A*(x+1),B*x,x)
            return
        top=h*B//d+1
        lo=t-1
        while top-lo>1:
            mid=(top+lo)//2
            if enough(mid):
                lo=mid
            else:
                top=mid
        while t<top:
            if (t+1)%(1<<(h+1)) and gcd(t,m)==1 and gcd(m,(t+1)//gcd(B,t+1))==1 and len(factor(t))==1:
                yield from visit(m*t,A*(t+1),B*t,t)
            t += 2
    answers = sorted(visit(core,sigma(core),2*core,1))
    return answers,nodes

if __name__=='__main__':
    import sys
    from itertools import combinations
    for a in (list(map(int,sys.argv[1:])) or [*range(1,16),17,19]):
        ans,nodes = solve(2**a)
        if a<=12:
            assert ans == solve(2**a,False)[0]
        assert all(sigma(n)==2*n for n in ans)
        print(a,nodes,ans,flush=True)
    for n in [6,60,90,87360,146361946186458562560000]:
        odd = [p**e for p,e in factor(n) if p>2]
        for k in (1,2):
            count = 0
            for S in combinations(odd,k):
                result,_ = solve(n//prod(S))
                assert n in result and all(sigma(z)==2*z for z in result)
                count += 1
            print("recovery",n,k,count)
