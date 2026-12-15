from fractions import Fraction as F
from math import gcd, prod
from random import Random
rng=Random(1052)
# Synthetic arithmetic forests: rows need not be primes. All multipliers are -1 mod3.
# Verify folded identities, group partial denominators, positivity, bound and pole supports.
def build(depth):
    children=[build(depth-1) for _ in range(rng.randrange(3))] if depth else []
    m=rng.choice([2,8,20,50,32]) if children else rng.choice([8,20,50,32])
    D=m*prod(c[0] for c in children)
    P=m*prod(c[1] for c in children)-1
    node=(D,P,children,[(D,-F(1,D))],None)
    if not rng.randrange(2):return node
    ms=[rng.choice([2,8,20,50,32]) for _ in range(rng.randrange(1,5))]
    k=rng.randrange(1,5); M=prod(ms); Mj=1; V=0; terms=[]
    for j,mj in enumerate(ms):
        Mj*=mj; V+=M//Mj
        if j+1<len(ms): terms.append((D*Mj,-F(1,D*Mj)))
    G=(M-1)//gcd(V,M-1); C=F(V,D*(M-1)); D1=D*M**k
    R=C+sum((q for _,q in terms),F(0))
    terms += [(D*M,-R),(D1,C/M**k)]
    assert C<=F(1,D) and 0<R<=F(4,D*M)
    assert sum((q for _,q in terms),F(0))==-C*(1-F(1,M**k))
    assert C.denominator==D*(M-1)//gcd(V,D*(M-1))
    assert (D*G)%C.denominator==0
    if G%3==0:
        assert len(ms)%2==0 and V%3==0 and M%9==1
    for mj in ms*k:P=P*mj-1
    return (D1,P,[node],terms,(D*M,D1,G))

def atoms(node):
    D,P,kids,ts,meta=node
    return [(d,id(node),j,z) for j,(d,z) in enumerate(ts)]+[a for k in kids for a in atoms(k)]
def eval_node(node,S,scale):
    D,P,kids,ts,meta=node
    active=[(d,z) for j,(d,z) in enumerate(ts) if (id(node),j) in S]
    c=sum((z for d,z in active),F(0))
    if active:
        assert c<=0 and c.denominator<=max(d for d,z in active)
        s=c.denominator
        for p in (2,5):
            while s%p==0:s//=p
        if meta and meta[0]<=scale<meta[1]:assert meta[2]%s==0
        else:assert s==1
    f=prod((eval_node(k,S,scale) for k in kids),start=F(1))+c
    assert 0<f<=1 and D*f>=2
    return f
from itertools import groupby
groups=0; atoms_checked=0
for trial in range(350):
    forest=[build(3) for _ in range(rng.randrange(1,4))]
    records=sorted([a for n in forest for a in atoms(n)],key=lambda a:(a[0],a[3],a[1],a[2]))
    N=len(records); final=prod(F(n[1],n[0]) for n in forest); seen=set();prev=F(1);den_bound=1
    for scale,group in groupby(records,key=lambda a:a[0]):
        group=list(group)
        assert abs(final-prev)<=F(4*N,scale)
        for d,n,j,z in group:
            assert abs(z)<=F(4,d)
            seen.add((n,j)); den_bound*=d
        value=prod(eval_node(n,seen,scale) for n in forest)
        assert abs(value-prev)<=F(4*len(group),scale)
        assert value.denominator<=den_bound
        diff=F(939,640)*value-1
        if diff:assert abs(diff)>=F(1,640*value.denominator)
        prev=value; groups+=1; atoms_checked+=len(group)
    assert prev==final
print('synthetic folded group controls:',groups,'groups;',atoms_checked,'corrections')
# exact modulus 313 translation: every nonzero initial & drift hits zero by 312.
for V in range(1,313):
    vi=pow(V,-1,313)
    for q in range(1,313):
        j=q*vi%313
        assert 1<=j<=312 and (q-j*V)%313==0
print('313 prime-return controls:',312**2)
# all proposed constants and exact rational protection
assert F(3,4)*F(313,160)==F(939,640)
assert F(640,939).denominator==3*313 and 9*313**2==881721
assert F(1)+F(256,20)>3 # exp(X/20)>=1+X/20>3
m1,m2=2**39*5**58,2**39*5**2
M,V=m1*m2,m2+1
G=(M-1)//gcd(V,M-1)
assert m1%3==m2%3==2 and M%881721==1 and V%939==0
assert V%9!=0 and V%(313**2)!=0 and G%939==0
print("exact simultaneous pole arithmetic example: verified (not a prime path)")
print('PASS: arithmetic controls, not proof of absolute boundedness')
