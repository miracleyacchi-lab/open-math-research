"""Finite exact regressions for approximation, symbolic cancellation and packet indices."""
from fractions import Fraction
from math import gcd, lcm, prod
from sympy import symbols, Poly, factorint, divisors, n_order
import random
R=random.Random(1052)
v=symbols("v")

# Weighted approximation with genuine integer exponent data.
def approx(a,u,A):
    L=A*max(1,len(u)); old={}
    for j in range(min(a,L**len(u))+1):
        key=tuple(((j*x)%a)*L//a for x in u)
        if key in old:
            k=old[key];t=j-k;q=[j*x//a-k*x//a for x in u]
            eps=[Fraction(t*x,a)-y for x,y in zip(u,q)]
            assert sum(map(abs,eps))<Fraction(1,A)
            return t,q,eps
        old[key]=j
    raise AssertionError("pigeonhole")

n=bad=mixed=0
for _ in range(1200):
    A=R.randrange(4,15); blocks=[]; u=[]
    for i in range(R.randrange(1,4)):
        word=[R.randrange(1,10) for _ in range(R.randrange(1,4))]
        k=R.choice([R.randrange(1,15),R.randrange(25,180)])
        W=R.randrange(0,5)
        st=len(u);u+=word+[k*sum(word)]
        blocks.append((st,len(word),k,sum(word),W))
    a=sum(k*H for st,t,k,H,W in blocks)+R.randrange(1,15)
    t,q,eps=approx(a,u,A)
    ds=[]; X=sum(k*W for st,j,k,H,W in blocks)
    for st,j,k,H,W in blocks:
        delta=q[st+j]-k*sum(q[st:st+j])
        assert delta==k*sum(eps[st:st+j])-eps[st+j]
        if delta:
            assert k>A*abs(delta)
            ds.append((abs(delta),k,H,W))
            if W:mixed+=1
    assert sum((Fraction(d,k) for d,k,H,W in ds),Fraction(0))<Fraction(1,A)
    if ds:
        assert sum(k*H for d,k,H,W in ds)>A*sum(d*H for d,k,H,W in ds)
        if X<=A:assert not any(W for d,k,H,W in ds)
        bad+=len(ds)
    n+=1
# Forced examples, genuine t=1 approximation with several long repetitions.
for A in range(4,40):
    for t in range(1,8):
        k=A*30; a=k*t+1
        # word exponent 1 and repeated exponent k; approx t gives qU=1
        es=[Fraction(t,a),Fraction(t*k,a)-1]
        assert sum(map(abs,es))<Fraction(1,A)
        assert Fraction(1,k)<Fraction(1,A)
        assert k>A
        n+=1;bad+=1
print("integer approximation controls:",n,"incoherent cases:",bad,"random mixed cases:",mixed)

# Coherent exact geometric identity and no local common root when incoherent and qM>0.
nc=ni=0
for _ in range(400):
    g=R.randrange(0,5); k=R.randrange(1,6); qM=R.randrange(1,5)
    H=R.randrange(1,9); W=R.randrange(0,4)
    Ma=2**H*5**W
    M=Ma*v**qM/Fraction(2**(g*qM))
    d=R.randrange(-k*qM,5)
    qU=k*qM+d
    assert qU>=0
    U=Ma**k*v**qU/Fraction(2**(g*qU))
    assert (U/M**k).simplify()==(v/Fraction(2**g))**d
    if d==0:
        assert ((U-1)-(M-1)*sum(M**r for r in range(k))).expand()==0
        nc+=1
    else:
        assert Poly(M-1,v).gcd(Poly(U-1,v)).degree()==0
        ni+=1
print("coherent cancellation:",nc,"incoherent local gcd:",ni)

# More direct controls of weighted Cauchy with integer square weights.
n=0
for A in range(4,40):
    for count in range(1,10):
        d=[R.randrange(1,5)**2 for _ in range(count)]
        W=[R.randrange(1,8)**2 for _ in range(count)]
        ks=[A*count*x+1 for x in d]
        assert sum(Fraction(x,k) for x,k in zip(d,ks))<Fraction(1,A)
        from math import isqrt
        assert sum(k*w for k,w in zip(ks,W))>A*sum(isqrt(x*w) for x,w in zip(d,W))**2
        n+=1
print("weighted square packing:",n)

# Exact packet-index condition: unique high index per source group forces J_A|g0.
n=fail=0
for a in range(1,1500,2):
    ds=divisors(a)
    for g0 in ds:
        for A in [4,5,7,10,17,30,70]:
            J=prod(q**min(alpha, max((j for j in range(alpha+1) if q**j<=2*A),default=0)) for q,alpha in factorint(a).items())
            buckets={}
            for d0 in ds:
                if d0*2*A>=a:
                    d=d0//gcd(d0,a//g0)
                    buckets[d]=buckets.get(d,0)+1
            if max(buckets.values(),default=0)<=1:
                assert g0%J==0
                n+=1
            if g0%J:
                assert max(buckets.values())>=2
                fail+=1
print("unique high packet index:",n,"forced collisions:",fail)

# Actual primitive-prime packet assignments where pure-period division is impossible.
n=0
for a in range(3,40,2):
    for p in factorint(2**a+1):
        if n_order(2,p)==2*a:
            assert all(pow(2,H,p)!=1 for H in range(1,a+1))
            n+=1
print("primitive pure-word exclusions:",n)
print("PASS (finite arithmetic regressions only)")
