from fractions import Fraction as F
from math import gcd, prod, isqrt
from random import Random
# Exact minimum smooth period satisfying both higher congruences.
L=9*313**2; M0=2**78*5**60
best=[]; count=0
for h in range(1,M0.bit_length()+1):
    m=2**h;w=0
    while m<=M0:
        count+=1
        if m%L==1:best.append((m,h,w))
        m*=5;w+=1
assert best==[(M0,78,60)]
assert (6*M0**2+1).bit_length()==438
assert 640*8*M0>2**229
print('exact smooth minimum:',count,'pairs;',best[0][1:],'minimum X>=438')
# Every nonzero translation permutes residues; arbitrary s prime, copy-return thresholds.
ps=[s for s in range(3,150) if all(s%d for d in range(2,isqrt(s)+1))]
num=0
for s in ps:
    for V in range(1,s):
        vi=pow(V,-1,s)
        for q in range(s):
            j=q*vi%s
            assert 0<=j<=s-1 and (q-j*V)%s==(q-(j+s)*V)%s==0
            if q: assert 1<=j<=s-1
            num+=1
print('copy-return controls:',num)
# Algebraic word example from previous report excluded as single-open due to excess v3(G).
m1,m2=2**39*5**58,2**39*5**2; M=m1*m2;V=m2+1
G=(M-1)//gcd(M-1,V)
assert G%9==0
# Synthetic folded-block identities, terminal/source algebra and exterior bounds.
rng=Random(1052);fold=0
for _ in range(500):
    ms=[rng.choice([2,8,20,50]) for _ in range(rng.randrange(1,5))]
    M=prod(ms);V=sum(prod(ms[j+1:]) for j in range(len(ms)))
    g=gcd(V,M-1);G=(M-1)//g;U=V//g
    q=rng.randrange(7,1000);k=rng.randrange(2,8)
    C=G*q-U;p=q
    for m in ms*k:p=m*p-1
    assert G*p==C*M**k+U
    assert F(p,p-F(U,G))==1+F(U,C*M**k)
    # modal exterior exact numerator identity (not a solution or zero-state assumption)
    ell=rng.randrange(0,9);r=2**ell*(p-1)+1
    assert G*r-C*M**k*2**ell==G-2**ell*(G-U)
    # product with arbitrary positive smooth continuation and reduced phase
    tail=[rng.choice([2,4,10,20]) for _ in range(rng.randrange(0,6))]
    R=p;J=1;V1=0
    for m in tail:R=m*R-1;J*=m;V1=m*V1+1
    assert G*R-C*M**k*J==J*U-G*V1
    fold+=1
print('folded/exterior algebra controls:',fold)
# Verify exterior mass inequalities on arbitrary constructed integer choices.
# These are implication controls, not actual UPNs.
num=0
rng=Random(939)
for _ in range(30000):
 a=rng.randrange(10,120);e=rng.randrange(4,60)
 h=rng.randrange(1,25);w=rng.randrange(0,15);k=rng.randrange(2,6)
 if h*k>a-8 or w*k>e-1:continue
 M=2**h*5**w
 dh=rng.randrange(0,a-8-h*k+1);dw=rng.randrange(0,e-1-w*k+1)
 D=2**dh*5**dw
 T=2**(a-8)*5**(e-1);Dout=T//(D*M**k)
 assert D*M**k*Dout==T
 R=5**e+2**a+1
 if F(R,2*Dout)>=M:continue
 assert Dout>1280*D*M**(k-2)
 num+=1
assert num>0
print('exterior mass implication controls:',num)
print('PASS (finite arithmetic checks only; no claim of full H2 proof)')
