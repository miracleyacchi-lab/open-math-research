from fractions import Fraction as F
from math import prod
from random import Random
# Exact fixed components, phase exponents, and all zero-target denominators.
assert prod(F(p+1,p) for p in (313,157,79))==F(320,313)
for X in range(256,769):
    Y=(5**X).bit_length()-1
    assert 2**Y<5**X<2**(Y+1)
    rho2=F(3*5**X,2**(Y+2))
    rho5=F(313*2**(Y-5),5**(X+1))
    assert rho2<2 and rho5<2
    assert (1/rho2).denominator>5**X and (1/rho5).denominator>5**X
    assert 100*(X+2)**2<=2**(X//2)
    assert F(21*(X+2)**2,2**X)<1
    assert F(2*X*(X+1),2**X-1)+F(8*(X+1)+5,2**X+1)<=F(20*(X+2)**2,2**X)
assert 14**2*30**12*3**9*4 < 100*10**24
print('phase, zero-target, tail and Matveev constant controls: 513 X values')
# Geometric path telescope identity and majorant.
for p in range(3,100):
    q=p
    f=F(1)
    for j in range(1,20):
        f*=F(q+1,q)
        q=2*q-1
        assert f==F(p+1,p-1)/F(q+1,q-1)
print('geometric path controls: 1843')
# Synthetic normalized trees and arbitrary repeated templates; not UPNs.
rng=Random(1052)
def build(depth):
    kids=[build(depth-1) for _ in range(rng.randrange(3))] if depth else []
    m=rng.choice([2,4,8,10,20,50]) if kids else rng.choice([4,8,10,20,50])
    D=m*prod(k[0] for k in kids)
    P=m*prod(k[1] for k in kids)-1
    node=(D,P,kids,[(D,-1)])
    if rng.randrange(2):
        ms=[rng.choice([2,4,10,20]) for _ in range(rng.randrange(1,4))]
        k=rng.randrange(1,5); M=prod(ms); D1=D*M**k
        ds=[]; Mj=1
        for j,mj in enumerate(ms):
            Mj*=mj
            if j+1<len(ms):
                ds.extend([(D*Mj,-1),(D*Mj*(M-1),-1),(D*M**(k-1)*Mj*(M-1),1)])
            else:
                ds.extend([(D*(M-1),-1),(D1*(M-1),1)])
        for mj in ms*k:P=P*mj-1
        return (D1,P,[node],ds)
    return node
def atoms(node):
    D,P,kids,ds=node
    return [(id(node),j,d,s) for j,(d,s) in enumerate(ds)] + [a for k in kids for a in atoms(k)]
def value(node,seen):
    D,P,kids,ds=node
    f=prod((value(k,seen) for k in kids),start=F(1))
    f+=sum((F(s,d) for j,(d,s) in enumerate(ds) if (id(node),j) in seen),F(0))
    assert 0<f<=1 and D*f>=2
    return f
count=0
for _ in range(250):
    forest=[build(3) for _ in range(rng.randrange(1,4))]
    aa=sorted([a for n in forest for a in atoms(n)],key=lambda a:(a[2],a[3],a[0],a[1]))
    seen=set();den=1;prev=F(1);final=prod(F(n[1],n[0]) for n in forest)
    N=len(aa)
    for i,(z,j,d,s) in enumerate(aa):
        assert abs(final-prev)<=F(N,d)
        seen.add((z,j));den*=d
        v=prod(value(n,seen) for n in forest)
        assert den%v.denominator==0 and abs(v-prev)<=F(1,d)
        prev=v;count+=1
    assert prev==final
print('exact rational template-prefix controls:',count)
print('PASS: arithmetic controls only; no assertion of full H2 or absolute X cap')
