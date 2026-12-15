from fractions import Fraction as F
from math import gcd, prod
import random
rng=random.Random(1052)
def v(n,p):
    assert n.denominator==1
    a=abs(n.numerator)
    if a==0: return float("inf")
    z=0
    while a%p==0: z+=1; a//=p
    return z
def block():
    word=rng.choices([2,8,10,20,50,1250],k=rng.randint(1,4))
    M=prod(word); V=0
    for m in word: V=m*V+1
    g=gcd(V,M-1); G=(M-1)//g; U=V//g
    q=rng.choice([7,13,19,31,37,61]); C=G*q-U
    k=rng.randint(2,5); Q=M**k
    t=F(U,G); p=F(C*Q+U,G)
    assert p.denominator==1 and p.numerator%2
    return G,C,Q,t,p
def evaluate(n,vals,affected):
    if isinstance(n,int):
        return vals[n], max(F(1),abs(vals[n])) if n in affected else vals[n], set([n]) if n in affected else set(),1,{}
    m,cs=n
    res=[evaluate(c,vals,affected) for c in cs]
    x=m*prod(o[0] for o in res)-1
    opens=set().union(*(o[2] for o in res))
    L=m*prod(o[1] for o in res)+bool(opens)
    D=m*prod(o[3] for o in res)
    paths={j:o[4].get(j,1)*m for o in res for j in o[2]}
    assert L>=max(1,abs(x))
    return x,L,opens,D,paths
checks=0
for trial in range(1800):
    r=rng.randint(1,5); s=rng.randint(0,4)
    blocks=[block() for _ in range(r)]
    A=[rng.choice([7,13,19,31,37]) for _ in range(s)]
    shadow=[b[3] for b in blocks]+[F(a) for a in A]
    actual=[b[4] for b in blocks]+[F(a) for a in A]
    # each terminal index used exactly once, optional new leaves and arbitrary branching
    forest=list(range(r+s))
    for _ in range(rng.randint(0,12)):
        count=rng.randint(0,min(3,len(forest)))
        cs=[forest.pop(rng.randrange(len(forest))) for _ in range(count)]
        forest.append((rng.choice([2,8,10,20,50]),cs))
    affected=set(range(r)); G=prod(b[0] for b in blocks)
    Zs=[evaluate(n,shadow,affected) for n in forest]
    Rs=[evaluate(n,actual,affected) for n in forest]
    Z=prod(x[0] for x in Zs); R=prod(x[0] for x in Rs)
    D=prod(x[3] for x in Zs)
    paths={j:m for x in Zs for j,m in x[4].items()}
    assert (G*Z).denominator==1 and (G*Z).numerator%2
    assert (626*G*Z-G).numerator%2
    assert abs(Z)<=F(5,2)**r*prod(A)*D
    assert prod(x[1] for x in Zs)<F(5,2)**r*prod(A)*D
    for prime in (2,5):
        d=min(v(F(b[1]*b[2]*paths.get(j,1)),prime) for j,b in enumerate(blocks))
        assert v(G*(R-Z),prime)>=d
        checks+=1
print("PASS 1800 synthetic arbitrary exterior forests, odd denominator, nonzero five constant, and uniform path envelopes")
print("PASS",checks,"path-amplified two/five valuation congruences")
print("LIMIT synthetic labels need not be prime; no proof of absolute X cap or actual UPN")
