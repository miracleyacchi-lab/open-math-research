from fractions import Fraction as F
from math import gcd
from itertools import combinations
primes=[3,5,7,11,13,17,19]
c=[0,0,0,0]
for g0 in range(1,101):
    x=F(1,2**g0)
    for r in primes:
        for d in (3,5,7):
            q=(2**(r*g0)+1)//(2**g0+1)
            assert F(2**((r-1)*g0),q)==(1+x)/(1+x**r)>1+x**d
            c[0]+=1
for g in range(1,61):
    for r,s in combinations(primes,2):
        old=2**g+1
        assert gcd(2**(g*r)+1,2**(g*s)+1)==old
        c[1]+=1
for g in range(3,257):
    q=2**(2*g)-2**g+1
    path=[1+2**(j+1)*(2**g-1) for j in range(g)]
    assert path[-1]==q and all(p==2*r-1 for r,p in zip(path,path[1:]))
    if g%2: assert path[0]%3==0 and path[0]>3
    else:
        b=g&-g
        if b<g:
            M=2**b+1
            assert (2**g+1)%M==0 and (path[2*b-1]+1)%M==0
        elif g>=16:
            assert any(p%11==0 and p>11 for p in path[:10])
        else: assert (g==4 and path[2]==121) or (g==8 and path[0]==511)
    c[2]+=1
for g in range(3,257):
    x=F(1,2**g)
    assert F(2,3)*x/(1-x/2)<=F(32,45)*x<F(59,64)*x<=x-x*x/2-x**3
    c[3]+=1
assert F(8,7)*F(14,13)==F(1+F(1,4),1+F(1,64))
print('packet',c[0],'fork',c[1],'triple',c[2],'tail',c[3],'boundary 60->87360 PASS')
