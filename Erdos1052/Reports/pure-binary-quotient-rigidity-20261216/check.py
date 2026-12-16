from fractions import Fraction
from math import prod

def Q(m,r): return ((1 << (m*r))+1)//((1 << m)+1)

n=0
for m in range(1,41):
    x=1<<m
    for r in range(3,22,2):
        z=Q(m,r)
        assert z==sum((-x)**i for i in range(r))
        D=m*(r-1)
        assert 2**(D-1)<z<2**D
        assert Fraction(z,2**D)==Fraction(1+Fraction(1,2**(m*r)),1+Fraction(1,x))
        assert Fraction(z,2**D)>1-Fraction(1,x)
        B=(z-1)//x
        assert B%2==1 and 1+2*(B)+1==2**(m+1)*Q(m,r-2)
        for i in range(2,m+1): assert (1+2**i*B)+1==2*(1+2**(i-1)*B)
        assert m*(r-1)//(m+1)<=r-2
        n+=1
print('quotient and ladder checks:',n)
for t in range(3,1001):
    m=2**t
    i=5 if m%12==4 else 3
    assert m%12 in (4,8) and i<=m
    assert (1+pow(2,i,13)*(pow(2,m,13)-1))%13==0
assert 1+2**3*(2**4-1)==121 and Q(2,5)==205
assert [1+2**i*(2**2-1) for i in (1,2)]==[7,13]
for m in range(1,101): assert Q(m,3)%5!=0
print('modular obstructions and mod-5 nonpayment: PASS')
for g in [1,2,4,8]:
    for seq in [(3,3,5),(5,3,7),(7,5,3),(3,11),(13,),()]:
        m=g; v=2**g+1
        for r in seq:
            z=Q(m,r); v*=z; m*=r
        assert v==2**m+1
print('disjoint source factorization identities: 24 PASS')
ps=[(2,6),(3,1),(5,1),(7,1),(13,1)]
n=prod(p**e for p,e in ps)
assert n==87360 and prod(p**e+1 for p,e in ps)==2*n
assert (2**6+1)==5*Q(2,3) and Q(2,3)==13 and 13+1==2*7 and 7+1==8
print('actual UPN 87360 and pure block: PASS')
