from fractions import Fraction as F
from itertools import product
from math import prod
from sympy import divisors, mobius

def packet(q,g,k):
    out=F(1)
    for j in divisors(k): out*=F(q**(g*j)+1)**int(mobius(k//j))
    assert out.denominator==1
    return out.numerator

pairs=coeff=constants=0
for q,g,k,r in product([3,5,7,11],[1,2,4],[1,3,5,9,15,25],[3,5,7]):
    if k%r==0: continue
    assert packet(q,g,k)*packet(q,g,k*r)==packet(q,g*r,k)
    pairs+=1
for s in range(1,5):
    for us in product(range(1,5), repeat=s):
        grid=list(product(*(range(u+1) for u in us))); N=prod(u+1 for u in us)
        alpha=lambda u:F(u*(u-1),2*(u+1))
        beta=lambda u:F(1,u)+F(u-1,2)
        for i,u in enumerate(us):
            groups=[]
            for ex in grid:
                if ex[i]==1:continue
                j=list(max(t-1,0) for t in ex)
                if ex[i]==0:j[i]=1
                groups.append(j)
            assert len(groups)==N*u//(u+1)
            for j,v in enumerate(us):
                assert F(sum(g[j] for g in groups),len(groups))==(beta(u) if j==i else alpha(v))
            assert F(u,u+1)*beta(u)>=F(1,2)
            if u>=2: assert alpha(u)>=F(u,6)
            coeff+=1
for h in range(1,11):
    for C in [2**h,2**h+1,2**(h+1)-1]:
        E=2*C; B=(8*(h+1)*E)**(2**h-1)
        assert 32*E*B < 2**(2**h*(2*h+12))
        assert 2**h*(2*h+12)<=2**(5*h)
        constants+=1
print(f'PASS pairs={pairs} coefficient_axes={coeff} constants={constants}')
