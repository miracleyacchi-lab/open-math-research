from fractions import Fraction as Q
from math import isqrt, prod, gcd
from itertools import product

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def f(p): return Q(p+1,p)
def U(p): return Q(p+1,p-1)
E3=f(3)*f(11)*f(43)*U(343)
E7=f(7)*f(13)*f(103)*U(823)
E31=f(31)*f(61)*U(487)
E127=f(127)*U(1015)
assert (E3,E7,E31,E127)==(Q(256,171),Q(512,411),Q(256,243),Q(512,507))
for E, alternatives in [(E3,[f(3),f(3)*U(23),f(3)*f(11)*U(109)]),
    (E7,[f(7),f(7)*U(55),f(7)*f(13)*U(181)]),
    (E31,[f(31),f(31)*U(247)]),(E127,[f(127)])]:
    assert all(v<E for v in alternatives)
for p in (85,25,205,121,253,2047): assert not prime(p)
C=E3*E7*E31*E127*Q(3072,3071)
assert C==Q(17592186044416,8863611798717)
assert C<Q(199,100) and C/E3<Q(4,3) and C/E7<Q(8,5) and C/E3/E7<Q(12,11)
print('Pure cap exact',C)
def chi(k):return 1 if k%8 in (1,7) else -1
def N(k):return 2**k-chi(k)*2**((k+1)//2)+1
def T(k):return 2**k+chi(k)*2**((k+1)//2)+1
assert N(1)==1 and N(3)==13 and N(5)==41
assert prime(13) and prime(7) and prime(41) and prime(3)
assert 13+1==2*7 and 7+1==8 and 41+1==2*3*7 and 3+1==4
assert N(11)==2113 and all(prime(p) for p in (2113,151,19))
assert (2113+1)%151==0 and (151+1)%19==0 and (19+1)%5==0
assert N(13)%53==0 and prime(53) and (53+1)%27==0
assert 1+2**3*(2**4-1)==121 and 1+2*(2**8-1)==511==7*73
assert {pow(2,i,11) for i in range(1,11)}==set(range(1,11))
for m in range(10,201):
    if pow(2,m,11)!=1:
        hits=[i for i in range(1,11) if (1+pow(2,i,11)*(pow(2,m,11)-1))%11==0]
        assert len(hits)==1
    else:
        assert m%10==0
        z=2**(m//5)
        p=z**10-z**5+1; g=z*z-z+1
        assert 1<g<p and p%g==0
print('Finite exceptions and 191 modulus-11 regression controls verified')

x=Q(1,256)
assert 2/(1+x+x*x/2)>Q(199,100)
assert Q(5,4)/(1+x+x*x/2)>Q(6,5)
assert Q(5,4)/(1-x+x*x/2)<Q(13,10)
for r in range(3,301):
    x=Q(1,2**r)
    S=x**3/(2*(1-x*x/2))
    assert S<x**3
    fm=1-x+x*x/2; fp=1+x+x*x/2
    for L0 in (fp,1/fm):
        assert L0*(1-S)>1/(1-2*x/3)
        assert L0/(1-S)<1/(1-x)
    if r>=9:
        assert 2*(1-x)>Q(199,100)
        for L0 in (fp,1/fm): assert L0*(1-S)>1+x-2*x**3
        assert 1/((1-5*x/8)*(1-x/3))<1+x-2*x**3
        p=2**(r+1)-1
        assert f(p)*U(8*p-1)==1/(1-5*x/8)
    assert 2*(1-x)>Q(8,5)
print('Exact interval regressions: 298 dyadic x values')
def packet(fac,fn):
    num=den=1
    for bits in product((0,1),repeat=len(fac)):
        k=prod(p**(j-b) for (p,j),b in zip(fac,bits))
        if sum(bits)%2:den*=fn(k)
        else:num*=fn(k)
    assert num%den==0
    return num//den
count=0
# Finite, independently exact products; NOT a check of unbounded exponents.
for fac in [[(p,j)] for p in (3,7,11,19,23,31) for j in (2,3,4) if p**j<=30000]+[[(p,2),(q,1)] for p in (3,7,11,19,23) for q in (3,5,7,11,13) if p!=q and p*p*q<=30000]+[[(3,2),(5,2),(7,1)],[(3,2),(7,2),(11,1)]]:
    d=prod(p**j for p,j in fac); R=prod(p for p,j in fac); c=d//R
    if c<7 or c%4!=3: continue
    E=prod(p**(j-1)*(p-1) for p,j in fac)
    nd=packet(fac,N);td=packet(fac,T)
    assert nd*td==packet(fac,lambda k:4**k+1)
    assert gcd(nd,td)==1 and nd%5 and td%5
    vals=sorted((Q(nd,2**E),Q(td,2**E)))
    assert vals[0]<1<vals[1]
    x=Q(1,2**((c-1)//2))
    for L in (1/vals[0],vals[1]):
        assert 1/(1-2*x/3)<L<1/(1-x)
    count+=1
print('Exact signed packet interval controls:',count)
print('PASS: regressions only; mathematical universal arguments in PROOF.md')
