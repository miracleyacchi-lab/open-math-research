from pathlib import Path
from fractions import Fraction as F
from math import gcd, prod
from random import Random
g=[tuple(map(int,l.split())) for l in Path('graph.log').read_text().splitlines()]
f=[tuple(map(int,l.split())) for l in Path('graph_forward.log').read_text().splitlines()]
b=[int(x) for x in Path('candidates.txt').read_text().splitlines()]
assert [x[0] for x in g]==b
assert [x[:5]+x[6:] for x in g]==f
assert len(g)==33 and all(x[4:6]==(0,0) for x in g)
assert sum(x[2] for x in g)==35059128 and sum(x[3] for x in g)==26781348
assert max(x[-1] for x in g)==133 and g[0][-1]==38
caps={D:6*D*D*(2*D+1)*(1<<J) for _,D,_,_,_,_,J in g}
assert max(caps.values())<1<<197
assert caps[939]<1<<72
assert 5**103 >= (1<<198)*10**12
assert 5**49 >= (1<<73)*10**12
print("33 acyclic graphs, both directions and weighted maxima agree")
print("states",sum(x[2] for x in g),"edges",sum(x[3] for x in g))
print("uniform coefficient bits",max(caps.values()).bit_length())
# Synthetic finite mixed tails (not asserted prime or UPN). Choose rational ideal
# initial theta with denominator D, larger than actual finite tail; establish
# exact propagation and the first-bad-prefix lower bound by arbitrary tests.
rng=Random(1052);count=0
for b,D,_,_,_,_,J in g:
    for _ in range(150):
        k=rng.randrange(0,12)
        ms=[]
        for j in range(k):
            h=rng.randrange(1,9);w=rng.randrange(0,5)
            if (h+w)%2==0:h+=1
            ms.append((1<<h)*5**w)
        M=1;actual=F(0)
        for m in ms:
            M*=m;actual+=F(1,M)
        # First rational grid point above the actual sum coprime to D.
        r=actual*D
        r=r.numerator//r.denominator+1
        while gcd(r,D)!=1:r+=1
        ideal=F(r,D);delta=ideal-actual
        assert delta>0
        M=1
        for m in ms:
            ideal=m*ideal-1;actual=m*actual-1;M*=m
            assert ideal-actual==M*delta and ideal.denominator==D
            assert 0<=actual<1
        assert actual==0
        assert delta>=F(1,2*D*D*(2*D+1)*(1<<J))
        count+=1
print("mixed-tail exact propagation controls",count)
print("all checks passed")
