from random import Random
from fractions import Fraction
from math import prod
import sympy as s
rng=Random(20261216)

def word(q,ms,k):
    for _ in range(k):
        for m in ms:
            q=m*q-1
    return q

for _ in range(1500):
    q=rng.randrange(3,500,2)
    ms=[2**rng.randrange(1,5)*5**rng.randrange(0,3) for _ in range(rng.randrange(1,5))]
    k=rng.randrange(1,8)
    M=prod(ms); V=1
    # V=1+m_t+...+m_t ... m_2
    V=sum(prod(ms[j:]) for j in range(1,len(ms)+1))
    U=M**k
    p=word(q,ms,k)
    assert p*(M-1)==U*(M-1)*q-V*(U-1)
    assert p%2==1 and (M-1)%2==1 and V%2==1
print("1500 exact repeated-affine and odd numerator controls")

# A moving monomial substitution at a 2-adic unit source fiber.
# For these synthetic controls, specialize all other coordinates to integers;
# a full polynomial resultant/gcd verifies every root of Y^L+1.
y=s.Symbol('y')
for _ in range(160):
    L=rng.randrange(1,9)
    source=5**rng.randrange(1,6)
    def coord(even=True):
        j=rng.randrange(-4,5)
        z=2**rng.randrange(1,5)*5**rng.randrange(0,4)
        return s.Rational(z)*s.Rational(source)**(-j)*y**j,z
    z0,m0=coord(); z1,m1=coord(); z2,m2=coord()
    x=(z0*(z1-1)*(z2-1)-1)
    U,U0=coord()
    M=z1*z2; V=1+z2
    F=s.expand(U*(M-1)*x - V*(U-1))
    actual=F.subs(y,source)
    assert actual==U0*(m1*m2-1)*(m0*(m1-1)*(m2-1)-1)-(1+m2)*(U0-1)
    # U independent in this control, but still even. Multiplying by y^d
    # does not alter coprimality with y^L+1.
    P=s.Poly(s.expand(F*y**24),y,domain=s.QQ)
    assert s.gcd(P,s.Poly(y**L+1,y,domain=s.QQ)).degree()==0
print("160 exact Laurent substitution/fiber coprimality controls")

# Binary residue protection: selected rows below a charged ancestor,
# including that ancestor. Arbitrary same-valuation units mod 5.
for _ in range(2000):
    n=rng.randrange(1,40)
    parent=[-1]+[rng.randrange(j) for j in range(1,n)]
    child=[[] for _ in range(n)]
    for j in range(1,n):child[parent[j]].append(j)
    w=[rng.randrange(0,3) for _ in range(n)]
    m=[2**rng.randrange(1,10)*5**t for t in w]
    protected=[]
    for j in range(n):
        protected.append(w[j]>0 or (j>0 and protected[parent[j]]))
    m2=[(a if not protected[j] or rng.randrange(2)==0 else
         5**w[j]*rng.choice([1,2,3,4])) for j,a in enumerate(m)]
    def evalm(a):
        p=[0]*n
        for j in reversed(range(n)):p[j]=(a[j]*prod(p[k] for k in child[j])-1)%5
        return p[0]
    assert evalm(m)==evalm(m2)
print("2000 charged-ancestor residue controls")
print("all finite regressions passed; moving-gcd theorem not computationally verified")
