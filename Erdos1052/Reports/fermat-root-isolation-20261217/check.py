from fractions import Fraction as F
from math import isqrt, prod
from functools import lru_cache
B=2**20
S=[7,13,19,31,37,61,73,103,127,199,397,487,499,997,1279]
FIX13={7,13}; FIX313={79,157,313}
# SPF and leaf-mask enumeration, independently checked in independent.py.
sp=list(range(B+2))
for p in range(2,isqrt(B+1)+1):
    if sp[p]==p:
        for j in range(p*p,B+2,p):
            if sp[j]==j: sp[j]=p
leaves=[]; trees={}
for p in range(7,B+1,6):
    if sp[p]!=p: continue
    n=p+1
    for q in (2,5):
        while n%q==0:n//=q
    m=0; f=F(p+1,p); v={p}; ok=True
    while n>1:
        q=sp[n]; n//=q
        if q not in trees or m&trees[q][0]:ok=False;break
        a,b,c=trees[q];m|=a;f*=b;v|=c
    if not ok:continue
    if not m:m=1<<len(leaves);leaves.append(p)
    trees[p]=(m,f,frozenset(v))
T=F(B+1,B-1); w=F(7,36);q=5
while 2*q<=B+1:
    n=2*q
    while n<=B+1:
        if n%3==2:w-=F(2,n)
        n*=2
    q*=5
U=F(4,3*B)+w
assert U==F(12124939,921600000000)
assert len(trees)==1673 and len(leaves)==24

def cap(ban):
    best={}
    for m,f,v in trees.values():
        if not v&ban:best[m]=max(best.get(m,F(0)),f*T)
    one={m:f for m,f in best.items() if m.bit_count()==1}
    for m,f in best.items():
        assert m&sum(one)==m
        assert f<=prod(x for b,x in one.items() if b&m)
    return F(4,3)*prod(one.values())/(1-U)

def corrections(a,p,e):return (1+F(1,2**a))*(1+F(1,p))*(1+F(1,5**e))
C13=cap(FIX13)*F(16,13)
assert C13<F(1981882,1000000)
for a,p in [(8,257),(16,65537),(32,193),(64,129)]:
    v=C13*corrections(a,p,6);assert v<2
    print('exclude v2(e)=1',a,p,float(v))
for p in S:
    v=cap(FIX313|{p})*F(320,313)*corrections(20,2**21+1,41)
    assert v<2
    print('forced high s',p,float(v))
assert all(sp[p]==p for p in (257,65537))
assert all(sp[p]!=p for p in (65,129))
# Independent analytic small-prime path cap, no large prime primality assumption.
def prime(n):return n>1 and all(n%d for d in range(2,isqrt(n)+1))
@lru_cache(None)
def path(z,k=3):
    if not k:return F(z+1,z-1)
    return F(z+1,z)*max([F(14*z,14*z-2)]+[path(t*z-1,k-1) for t in (2,8) if prime(t*z-1)])
P=F(4,3)*prod(path(z) for z in (7,31,127))*F(3072,3071)
assert P==F(52613349376,29841745383)
D={7:F(2,9),11:F(13,180),13:F(4,117),17:F(4,54)}
for q,d in D.items():
    v=P/(path(7) if q==7 else 1)/(1-d)*(1+F(1,q*q))
    assert v<F(1917,1000)
    assert v*(1+F(1,257))*(1+F(1,256))<2
    assert v*(1+F(1,33))*(1+F(1,65536))<2
    print('other repeated prime cap',q,float(v))
# General active-support extension of the inherited pure gap.
assert (1+F(1,2**39))*(2-F(1,2**35)) < 2*(1-10*F(1,2**41))*(1-F(1,2**41))
print('PASS',len(trees),len(leaves),U)
