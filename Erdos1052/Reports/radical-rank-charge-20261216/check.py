from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def subsets(rs):
    return [prod(s) for n in range(len(rs)+1) for s in combinations(rs,n)]

def val2(n):
    return (n & -n).bit_length()-1

def v2(x):
    return val2(x.numerator)-val2(x.denominator)

def trunc(q,m,rs,j):
    a=F(1)
    for n in range(j+1):
        for ss in combinations(rs[:j],n):
            a*=F(q**(m*prod(ss))+1,q**(m*prod(ss)))**((-1)**(len(rs)-n))
    return a

n=0
for q,m,s in product((3,5,7,11),(1,2,3,4),range(1,5)):
    for rs in combinations((3,5,7,11),s):
        f=trunc(q,m,rs,s)
        d=m*prod(r-1 for r in rs)
        assert F(1,2)<f<2 and (f*q**d).denominator==1 and v2(f)==0
        assert abs(f-1)<F(4,q**m)
        for j in range(s):
            f0=trunc(q,m,rs,j)
            assert abs(f/f0-1)<F(4,q**(m*rs[j]))
            assert (1/f0).denominator<=2**(2**j)*q**(m*prod(1+r for r in rs[:j]))
            assert v2(f0)==(0 if j else (-1)**s*val2(q**m+1))
            n+=1
print('truncation checks',n)
for h in range(1,257):
    a=2**h*(2*h+12)
    assert (2*h+5)*2**h+2-h<a<=2**(5*h)
print('constant checks',256)
n=0
for s in range(5):
    for us in product(range(1,5),repeat=s):
        es=list(product(*(range(u+1) for u in us)))
        w=prod(F(u+2,2) for u in us)
        weights=[F(1,2**sum(i>0 for i in v)) for v in es]
        assert sum(weights)==w
        for j,u in enumerate(us):
            assert sum(t*v[j] for t,v in zip(weights,es))==w*F(u*(u+1),2*(u+2))
            assert F(u+1,2*(u+2))>=F(1,3)
        n+=1
print('aggregate coefficient checks',n)
