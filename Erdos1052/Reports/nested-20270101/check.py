from fractions import Fraction
from math import prod,gcd
from sympy import factorint, isprime

for n in (6,60,90,87360,146361946186458562560000):
    f=factorint(n)
    rows={p:p**e for p,e in f.items()}
    assert prod(x+1 for x in rows.values())==2*n
    for p,e in f.items():
        assert sum(factorint(x+1).get(p,0) for x in rows.values())==e+int(p==2)

    X=sorted(rows.values())
    def verify(order):
        a,b=1,1
        nums=[1]
        for x in order:
            u,v=gcd(x,b),gcd(x+1,a+b)
            assert (a*x-b)%(u*v)==0
            c,d=(a*x-b)//(u*v),b*(x+1)//(u*v)
            assert gcd(c,d)==gcd(c,a)==1
            assert Fraction(a+b,b)*Fraction(x,x+1)==Fraction(c+d,d)
            assert (c==1)==(a*x-b>0 and b*(a+b)%(a*x-b)==0)
            a,b=c,d
            nums.append(a)
        assert nums[-2:]==[1,0]
        return nums
    print(n, "ascending",verify(X))
    if len(X)<10: continue
    # Find a run attaining the maximum possible length len(X)-2.
    from functools import cache
    @cache
    def part(mask):
        R=prod((Fraction(x+1,x) for i,x in enumerate(X) if mask>>i&1),start=Fraction(1))
        a=(R-1).numerator
        while a and gcd(a,n)>1: a//=gcd(a,n)
        return a
    def run(mask,used):
        if mask.bit_count()==1: return []
        for i,x in enumerate(X):
            if mask>>i&1:
                nxt=mask^(1<<i)
                z=part(nxt)
                if nxt.bit_count()>1 and (z<=1 or gcd(z,used)>1): continue
                r=run(nxt,used*z)
                if r is not None: return [x]+r
    mask=(1<<len(X))-1
    order=run(mask,1)
    if order is not None:
        order+=list(set(X)-set(order))
        print("order",order)
        print("numerators",verify(order))
        for x in order[:-1]:
            mask^=1<<X.index(x)
            print(x,part(mask))
