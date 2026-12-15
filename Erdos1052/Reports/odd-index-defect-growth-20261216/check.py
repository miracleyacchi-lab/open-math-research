from fractions import Fraction
from random import Random
from math import prod, isqrt, log, exp
from itertools import product

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def order2(p):
    x=2%p
    t=1
    while x!=1:
        x=2*x%p
        t+=1
    return t

for p,r,want in [(103,13,10),(73,37,34),(61,31,3),(397,199,97)]:
    assert prime(p) and prime(r) and (p+1)%r==0
    assert order2(r)-2==want
    assert (1+pow(2,want+1,r)*(p-1))%r==0
    print('child-based guard',p,r,want)
guard=0
for r in range(7,350):
    if not prime(r): continue
    T=order2(r)
    for m in (2,4,6,8,10,12):
        P=m*r-1
        assert all((1+pow(2,j,r)*(P-1))%r for j in range(T-1))
        assert (1+pow(2,T-1,r)*(P-1))%r==0
        guard+=1
print('pure chain modular controls:',guard)

# Independent direct integer identity and sorted partial atomic evaluation.
rng=Random(1052)
# Node represented as (smooth base multiplier, children, modal length).
def gen(depth):
    k=rng.randrange(4) if depth else 0
    h=rng.randrange(1,5)
    w=rng.randrange(3)
    m=2**h*5**w
    if k==0: m=max(8,m)
    if k==1 and m==2: m=8  # unary base must be nonmodal
    return m,tuple(gen(depth-1) for _ in range(k)),rng.randrange(4)

def direct(t):
    m,children,k=t
    V=[direct(c) for c in children]
    p=m*prod(p for p,d in V)-1
    D=m*prod(d for p,d in V)
    return 2**k*(p-1)+1,2**k*D

def annotate(t,atoms):
    m,cs,k=t
    children=[annotate(c,atoms) for c in cs]
    D=m*prod(c[1] for c in children)
    # Base node negative atom; then at most two modal atoms.
    i=len(atoms);atoms.append((D,-1,i))
    if k:
        j=len(atoms);atoms.append((D,-1,j))
        d=2**k*D
        l=len(atoms);atoms.append((d,1,l))
    else:
        d=D;j=l=None
    return m,d,children,D,i,j,l

def partial(t,enabled):
    m,d,cs,D,i,j,l=t
    f=prod(partial(c,enabled) for c in cs)-Fraction(i in enabled,D)
    if j is not None:
        f-=Fraction(j in enabled,D)
        f+=Fraction(l in enabled,d)
    assert 0<f<=1 and d%f.denominator==0
    return f

def count(t,q):
    m,cs,k=t
    D=int((m//2)%q!=1)
    M=1
    for c in cs:
        d,n=count(c,q);D+=d;M+=n
    return D,M

runs=steps=0
for _ in range(350):
    forest=[gen(3) for _ in range(rng.randrange(4))]
    ats=[]
    a=[annotate(t,ats) for t in forest]
    F=prod(Fraction(p,d) for p,d in map(direct,forest))
    A0=prod(d for p,d in map(direct,forest))
    ats.sort()
    enabled=set();f=Fraction(1);denprod=1
    # q larger than all local normalized coefficients => hypothesis satisfied.
    defects,critical=map(sum,zip(*[count(t,101) for t in forest])) if forest else (0,0)
    # The largest c is 200; c=1 mod101 cannot occur for these smooth c.
    assert critical<=2*defects and len(ats)<=6*defects
    for d,sign,i in ats:
        enabled.add(i);denprod*=d
        new=prod(partial(t,enabled) for t in a)
        new=Fraction(new)
        assert 0<new<=1
        assert A0%new.denominator==0 and denprod%new.denominator==0
        assert abs(new-f)<=Fraction(1,d)
        # Protected integer never equals pure power of b (G>1 coprime b).
        for b,G in ((2,3),(5,626)):
            J=G*A0*new
            assert J.denominator==1 and int(J)%G==0
            assert G%b!=0
        f=new;steps+=1
    assert f==F
    runs+=1
print('atomic forest controls:',runs,'partial enablements:',steps)
# Exact integer upper bound on coefficient (square 10*C).
assert 14**2*30**12*3**9*2**2 < 10**28
# Elementary inequalities used in tail at boundary and along monotone ratio:
assert 4*(2*256+3)**2 < 2**128  # e^128 > 2^128
assert 52 < 2**64
for U in (256,300,512,1000):
    # equivalently scaled by exp(U/2), avoid underflow.
    assert 25+2*(2*U+3)**2*exp(-U/2)/(1-exp(-U))<=26
    assert log(52)<U/4
# Toy exception cardinality.
for K in range(1,15):
    B={q for q in range(7,1000) if prime(q) and any((pow(2,u,q)*pow(5,w,q)-1)%q==0 for u,w in product(range(K+1),repeat=2) if u+w)}
    assert len(B)<=4*K*(K+1)**2
    assert 10**K<2**(4*K)
print('Matveev coefficient, tail constants and exception counting controls: PASS')
print('PASS: arithmetic regressions only; no universal bound on X or H2 closure')
