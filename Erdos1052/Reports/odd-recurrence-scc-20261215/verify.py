from pathlib import Path
from math import gcd
from fractions import Fraction as F
from random import Random
from guarded import graph,cycle_counts
a=[tuple(map(int,l.split())) for l in Path('graph_old.log').read_text().splitlines()]
a2=[tuple(map(int,l.split())) for l in Path('graph_old_forward.log').read_text().splitlines()]
b=[tuple(map(int,l.split())) for l in Path('graph_new.log').read_text().splitlines()]
b2=[tuple(map(int,l.split())) for l in Path('graph_new_forward.log').read_text().splitlines()]
assert [x[:5]+x[6:] for x in a]==a2
assert [x[:5]+x[6:] for x in b]==b2
g=a+b
assert len(g)==46 and all(x[4:6]==(0,0) for x in g)
assert [int(l) for l in Path('candidates.txt').read_text().splitlines()]==[x[0] for x in g]
assert max(x[-1] for x in g)==144
states=sum(x[2] for x in g);edges=sum(x[3] for x in g)
assert (states,edges)==(94474536,72168120)
assert max(6*D*D*(2*D+1)*(1<<J) for _,D,_,_,_,_,J in g)<1<<218
assert 5**112>(1<<219)*10**12
print("46 graphs, forward/reverse and weights agree:",states,edges)
print("new uniform coefficient bits: 218")
# Exact periodic affine returns over all small primes and smooth blocks.
# The general finite-group recurrence proof is mathematical, not simulated.
rng=Random(1052);cnt=0
for q in [3,7,11,13,17,19,23,29,31,37,41,43,47,53,59]:
    for _ in range(200):
        ms=[]
        for j in range(rng.randint(1,8)):
            h=rng.randint(1,7);w=rng.randrange(5)
            if not (h+w)%2:h+=1
            ms.append(2**h*5**w)
        # compose affine maps mod q and find the exact permutation order
        u,v=1,0
        for m in ms:u,v=(m*u)%q,(m*v-1)%q
        x,y=1,0
        for k in range(1,q*(q-1)+1):
            x,y=(u*x)%q,(u*y+v)%q
            if (x,y)==(1,0):break
        else:raise AssertionError
        assert y==0 and x==1
        cnt+=1
print("affine group exact return controls:",cnt)
# Rational-state cycle congruence and order-q bound for arbitrary synthetic
# periodic words: theta=V/(M-1), D its reduced denominator.
cnt=0
for _ in range(3000):
    M,V=1,0
    for j in range(rng.randint(1,6)):
        h=rng.randint(1,7);w=rng.randrange(5)
        if not (h+w)%2:h+=1
        m=2**h*5**w
        M*=m;V=m*V+1
    theta=F(V,M-1);r,D=theta.numerator,theta.denominator
    assert 0<theta<=1
    if gcd(D,10)!=1:continue
    for q in [7,11,13,19,31,37]:
        if D%q==0:continue
        k=1;v=M%q
        while v!=1:v=v*M%q;k+=1
        assert k<=q-1
        # do not generate huge integers: M^k-1 divisible D*q.
        assert pow(M,k,D*q)==1
        cnt+=1
print("rational-cycle exact modulo-Dq controls:",cnt)
print("all checks passed")
