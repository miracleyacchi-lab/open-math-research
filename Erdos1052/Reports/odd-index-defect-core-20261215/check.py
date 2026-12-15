"""Algebraic controls, not a search for UPN or a universal X proof."""
from math import gcd, prod, lcm
from random import Random
from functools import reduce
rng=Random(1052)

# node: (c, tuple(children)); seed: (None, a)
def row(c,*kids): return c,tuple(kids)
def seed(a): return None,a
def value(n):
    c,kids=n
    if c is None:return kids
    return c*prod(1+2*value(x) for x in kids)-1
def gen(dep):
    c=2**rng.randrange(3)*5**rng.randrange(4)
    return row(c,*(gen(dep-1) for _ in range(rng.randrange(3) if dep else 0)))
def contract(n,root=True):
    c,kids=n
    if not root and rng.randrange(5)==0:return seed(value(n))
    return row(c,*(contract(x,False) for x in kids))
def walk(n,path=()):
    yield path,n
    if n[0] is not None:
        for i,x in enumerate(n[1]):
            yield from walk(x,path+(i,))
def fold(n,m):
    c,kids=n
    if c is None:return seed(kids%m)
    assert gcd(c,m)==1
    return row(c%m,*(fold(x,m) for x in kids))
def get(n,p):
    for i in p:n=n[1][i]
    return n
def vp(x,q):
    if not x:return None
    r=0
    while x%q==0:x//=q;r+=1
    return r
def lca(ps):
    i=0
    while all(len(p)>i and p[i]==ps[0][i] for p in ps):i+=1
    return ps[0][:i]
mods=[7,11,13,17,19,23,29,31,37,49,77,121,143]
n_fold=zero=one=targets=cores=two=comp=inc=val=first=0
for i in range(11000):
    m=rng.choice(mods)
    n=contract(gen(rng.randrange(1,5)))
    # Half of controls use smooth rows throughout. Others optionally choose
    # a general coprime root coefficient to force a congruent root.
    if i%2:
        c,ks=n
        P=prod(1+2*value(x) for x in ks)
        if gcd(P,m)==1:n=row(pow(P,-1,m)+m*rng.randrange(3),*ks)
    v=value(n)
    f=fold(n,m)
    assert value(f)%m==v%m
    nd=dict(walk(f))
    defects={p:(a if c is None else c-1) for p,(c,a) in nd.items() if (a>0 if c is None else c>1)}
    n_fold+=1
    if len(defects)==0:
        assert value(f)==0
        zero+=1
    elif len(defects)==1:
        assert value(f)%m
        one+=1
    if v%m:continue
    targets+=1
    if defects:
        assert len(defects)>=2
        ps=list(defects);z=lca(ps)
        assert nd[z][0] is not None
        core=set(p[:k] for p in ps for k in range(len(z),len(p)+1))
        t=sum(nd[p][0] is not None for p in core)
        G=reduce(gcd,(2**(len(p)-len(z))*B for p,B in defects.items()))
        D=prod(nd[p][0] if nd[p][0] is not None else 1+2*nd[p][1] for p in ps)
        vz=value(get(f,z))
        assert vz>0 and vz%lcm(m,G)==0
        assert vz<2**(t-1)*D
        assert value(f)==2**len(z)*vz
        cores+=1
        if len(ps)==2:
            two+=1
            a,b=ps
            x,y=defects[a],defects[b]
            L1,L2=len(a)-len(z),len(b)-len(z)
            if min(L1,L2)==0:
                if L2==0:a,b=b,a;x,y=y,x;L1,L2=L2,L1
                assert vz==x+2**L2*(x+1)*y and vz%m==0
                if gcd((x+1)*y,m)==1:
                    assert pow(2,L2,m)==(-x)*pow((x+1)*y,-1,m)%m
                comp+=1
            else:
                assert vz==2**L1*x+2**L2*y+2**(L1+L2)*x*y
                B=gcd(x,y)
                if gcd(B,m)==1:
                    assert (vz//(2**min(L1,L2)*B))%m==0
                    assert m*B<=2**max(L1,L2)*(x+y+x*y)
                inc+=1
    for q in (7,11,13,17):
        j=vp(v,q)
        if j is None or j<1:continue
        a={p:(s if c is None else c-1) for p,(c,s) in walk(n)}
        vs=[vp(x,q) for x in a.values() if x]
        if not vs:continue
        k=min(vs)
        if k<j:assert vs.count(k)>=2
        val+=1
        if k>=1:
            W=sum(2**len(p)*x for p,x in a.items())
            assert (W-v)%q**(2*k)==0
            first+=1
print("PASS modular folds",n_fold,"zero defects",zero,"excluded singleton defects",one)
print("PASS congruent-root controls",targets,"nonempty cores",cores)
print("PASS exact two-defect configurations",two,"comparable",comp,"incomparable",inc)
print("PASS valuation minima",val,"first-order protected sums",first)
# explicit high valuation controls: c values may be nonsmooth; algebra only.
for q in (7,11,13,17,19):
    for k in range(1,5):
        n=row(1+q**k,row(1+2*q**k),row(1+3*q**k,seed(q**k)))
        v=value(n)
        a={p:(x if c is None else c-1) for p,(c,x) in walk(n)}
        assert (sum(2**len(p)*x for p,x in a.items())-v)%q**(2*k)==0
print("PASS explicit first-order valuation controls",20)
# For compulsory seed example, note that 641 comes from normalized pair
# and exact controls test many arm lengths without claiming actual prime chains.
assert (51+36+51*36)//gcd(51,36)==641
for L1 in range(1,51):
    for L2 in range(1,51):
        vz=2**L1*51+2**L2*36+2**(L1+L2)*51*36
        assert vz//(2**min(L1,L2)*3)<=641*2**max(L1,L2)
print("PASS fixed-seed long-arm constants",2500)
print("Finite algebraic controls only; no unrestricted absolute X bound certified.")
