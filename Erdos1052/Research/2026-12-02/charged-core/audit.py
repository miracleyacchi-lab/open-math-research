from math import gcd, lcm, prod, isqrt
from fractions import Fraction
import json

# Exact trial division, restricted to small regression controls.
def factor(n):
    out={}; p=2
    while p*p<=n:
        if n%p==0:
            k=0
            while n%p==0: n//=p;k+=1
            out[p]=k
        p=3 if p==2 else p+2
    if n>1: out[n]=1
    return out

def v(n,p):
    t=0
    while n%p==0:n//=p;t+=1
    return t

def divisors(n):
    ds=[1]
    for p,k in factor(n).items():ds=[d*p**i for d in ds for i in range(k+1)]
    return sorted(ds)

def closure(n):
    ff=factor(n); w=ff.pop(5,0); ff.pop(2,0)
    if any(k!=1 for k in ff.values()): return None
    stack=list(ff); seen=set(); h=0;t=w; ct={}
    while stack:
        p=stack.pop()
        if p in seen:return None
        seen.add(p);f=factor(p+1);h+=f.pop(2,0);t+=f.pop(5,0)
        if any(k!=1 for k in f.values()):return None
        ct[p]=tuple(f);stack+=list(f)
    F=prod((Fraction(p+1,p) for p in seen),start=Fraction(1))
    return seen,h,t,F,ct

def binary(a):
    b=2**v(a,2); u=a//b; qs={}; fs={}; seen=set()
    for d in divisors(u):
        q=(2**(b*d)+1)//prod(qs[s] for s in qs if d%s==0)
        assert q*prod(qs[s] for s in qs if d%s==0)==2**(b*d)+1
        qs[d]=q; r=closure(q)
        if r is None or seen & r[0]:return None
        seen|=r[0];fs[d]=r
    F=prod((r[3] for r in fs.values()),start=Fraction(1))
    if F>=2:return None
    return b,u,qs,fs,seen,F

def ord2(p):
    r=1;k=0
    while True:
        r=2*r%p;k+=1
        if r==1:return k

def check(a,case):
    b,u,qs,fs,seen,F=case
    W=sum(x[2] for x in fs.values());H=sum(x[1] for x in fs.values())
    assert Fraction(2**H*5**W,2**a+1)==F
    c=b*lcm(*(d for d in fs if fs[d][2]>0))
    roots=[];w=v(2**a+1,5)
    assert w<=2
    for d,q in qs.items():
        for p in factor(q):
            if p in (2,5):continue
            o=ord2(p)
            assert o==2*b*d
            if closure(p)[2]>0:roots.append(p)
    if W>0:
        co=lcm(*([ord2(p)//2 for p in roots]+([2] if w==1 else [10] if w==2 else [])))
        assert c==co
    count=0
    for gd in divisors(u):
        g=b*gd
        if g%c:continue
        keep=[d for d in fs if gd%d==0];remove=[d for d in fs if gd%d!=0]
        assert sum(fs[d][2] for d in remove)==0
        Hrem=sum(fs[d][1] for d in remove)
        assert Hrem==a-g
        G=prod((fs[d][3] for d in remove),start=Fraction(1))
        assert G==Fraction(2**g+1,2**g)*Fraction(2**a,2**a+1)
        count+=1
    return dict(a=a,b=b,X=W,c=c,charged_roots=sorted(roots),odd_divisors_checked=count)

# No search-based inference about H2; finite controls of the identities only.
rows=[]
for a in range(1,33):
    case=binary(a)
    if case is not None:rows.append(check(a,case))
# Genuine known unitary perfect numbers in the 5-repeated-exponent family
known=[]
for a,e,P in [(2,1,{3}),(6,1,{3,7,13}),(18,4,{3,7,11,13,19,37,79,109,157,313})]:
    C=binary(a);assert C
    r=check(a,C);g=r['c'];five=closure(5**e+1);assert five
    assert C[4].isdisjoint(five[0]) and C[4]|five[0]==P
    for z in [a,g]:
        bb=binary(z);assert bb
        pp=bb[4]|five[0];assert bb[4].isdisjoint(five[0])
        n=2**z*5**e*prod(pp)
        assert (2**z+1)*(5**e+1)*prod(p+1 for p in pp)==2*n
        if z==a: n1=n
        else: n2=n
    if a==g:n2=n1
    known.append(dict(a=a,e=e,n=n1,c=g,reduced_n=n2,X=r['X']))
# Source-five cap modular certificate: ord_125(2)=100.
assert pow(2,100,125)==1 and pow(2,50,125)==124 and pow(2,20,125)!=1
assert factor(41)=={41:1} and factor(101)=={101:1}
assert (2**10+1)%41==0 and (2**50+1)%101==0
assert 42%3==0 and 102%3==0
# Independent integer check of the only permissible normalization for any pure removal.
normalizations=0
for a in range(1,100):
    for g in range(1,a+1):
        if a%g or a//g%2==0:continue
        ratio=Fraction(2**g+1,2**g)*Fraction(2**a,2**a+1)
        valid=[z for z in range(-4,5) if 1<=ratio*Fraction(2)**z<2]
        assert valid==[0]
        normalizations+=1
out=dict(status='ALL_CHARGED_CORE_ARITHMETIC_CONTROLS_PASSED',
         small_binary_sources=len(rows),odd_divisor_controls=sum(r['odd_divisors_checked'] for r in rows),
         normalization_controls=normalizations,known_unitary_perfect_controls=known,source_five_cap=True,rows=rows)
print(json.dumps(out,indent=2,sort_keys=True))
