from fractions import Fraction
from random import Random
from math import prod, isqrt, log
from itertools import product
rng=Random(1052)

def gen(depth):
    n=rng.randrange(4) if depth else 0
    m=2**rng.randrange(1,6)*5**rng.randrange(3)
    if n==0: m=max(8,m)
    if n==1 and m==2: m=8
    return m,tuple(gen(depth-1) for _ in range(n)),rng.randrange(5)

def direct(t):
    m,cs,k=t; C=[direct(c) for c in cs]
    return 2**k*(m*prod(p for p,d in C)-2)+1,2**k*m*prod(d for p,d in C)

def annotate(t,atoms):
    m,cs,k=t; cs=[annotate(c,atoms) for c in cs]
    D0=m*prod(c[0] for c in cs); D1=2**k*D0
    i=len(atoms); atoms.append((D0 if k==0 else D0//2,-1,i))
    j=None
    if k:
        j=len(atoms); atoms.append((D1,1,j))
    return D1,D0,cs,k,i,j

def partial(t,enabled):
    D1,D0,cs,k,i,j=t
    d=D0 if k==0 else D0//2
    f=prod((partial(c,enabled) for c in cs),start=Fraction(1))-Fraction(i in enabled,d)
    if j is not None: f+=Fraction(j in enabled,D1)
    assert 0<f<=1 and D1%f.denominator==0
    assert f*D1>=2
    return f

def counts(t,m):
    u,cs,k=t;c=u//2
    if c==1:D=J=0;B=1
    elif c%m==1:D=0;J=1;B=c
    else:D=1;J=0;B=1
    M=1
    for child in cs:
        d,j,b,n=counts(child,m)
        D+=d;J+=j;B*=b;M+=n
    return D,J,B,M

nforest=nsteps=nmod=0
for _ in range(600):
    forest=[gen(3) for _ in range(rng.randrange(5))]
    atoms=[]; ats=[annotate(t,atoms) for t in forest]
    A0=prod(d for p,d in map(direct,forest))
    target=prod((Fraction(p,d) for p,d in map(direct,forest)),start=Fraction(1))
    for m in (2,3,4,5,7,9,11,15,25,31,65,101,1000):
        C=[counts(t,m) for t in forest]
        D=sum(c[0] for c in C);J=sum(c[1] for c in C); B=prod(c[2] for c in C);M=sum(c[3] for c in C)
        assert M<=2*(D+J) and len(atoms)<=2*M
        assert B>=(m+1)**J
        nmod+=1
    enabled=set();f=Fraction(1);denprod=1
    for d,s,i in sorted(atoms):
        denprod*=d;enabled.add(i)
        fnew=prod((partial(t,enabled) for t in ats),start=Fraction(1))
        assert 0<fnew<=1 and A0%fnew.denominator==0 and denprod%fnew.denominator==0
        assert abs(fnew-f)<=Fraction(1,d)
        for b,G in ((2,3),(5,626)):
            assert (G*A0*fnew).denominator==1 and (G*A0*fnew).numerator%G==0
        f=fnew;nsteps+=1
    assert f==target
    nforest+=1
print('two-atom forests:',nforest,'partial enablements:',nsteps,'weighted arbitrary-modulus controls:',nmod)

# Exact identities for transfer-normalizations (formal exponent controls; not actual UPN).
def fpow(b,n):return Fraction(b)**n
nn=0
for X in range(1,70):
    Y=(5**X).bit_length()-1
    for a in (Y+10,Y+100,Y+1000):
        H=a-Y-2
        assert 3*2**H*5**X*fpow(2,-a)==Fraction(3,4)*fpow(2,-Y)*5**X
        nn+=1
    for e in (X+10,X+100,X+1000):
        if Y<6:continue
        H=Y-6;W=e-X-1
        assert 626*2**H*5**W*fpow(5,-e)==Fraction(313,160)*2**Y*fpow(5,-X)
        nn+=1
print('transfer-normalization controls:',nn)
# Finite elementary exception counting: number of primes > sqrt Z per integer.
def prime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def factor(n):
    ans=[];p=2
    while p*p<=n:
        if n%p==0:
            ans.append(p)
            while n%p==0:n//=p
        p+=1
    if n>1:ans.append(n)
    return ans
nexc=0
for Z in (100,500,2000,10000):
    for K in range(1,9):
        A=set()
        for u,w in product(range(K+1),repeat=2):
            if not u+w:continue
            a=2**u*5**w-1
            ps=[p for p in factor(a) if p*p>Z and p<=Z]
            assert prod(ps)<=a
            assert len(ps)<=2*K*log(10)/log(Z)
            A.update(ps)
            nexc+=1
        assert len(A)<=2*K*(K+1)**2*log(10)/log(Z)
print('large-prime divisor counting controls:',nexc)
assert 14**2*30**12*3**9*2**2<10**28
print('Matveev coefficient arithmetic: PASS')
print('PASS: finite controls only, no unconditional X upper bound')
