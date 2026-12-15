from fractions import Fraction as F
from math import prod,gcd
import random
rng=random.Random(1052026)
def val(n,p):
    n=F(n)
    if not n: return float("inf")
    def vp(x):
        z=0
        while x%p==0: z+=1;x//=p
        return z
    return vp(abs(n.numerator))-vp(n.denominator)
def block(word,q,k):
    M=prod(word); V=0
    for m in word: V=m*V+1
    g=gcd(V,M-1); G=(M-1)//g; U=V//g; C=G*q-U
    p=F(C*M**k+U,G); assert p.denominator==1
    return p,F(U,G),G,C,M,k
def evaluate(node,vals,marked):
    if isinstance(node,int):
        x=vals[node]
        return x,1 if node in marked else max(1,abs(x)),{node:1} if node in marked else {},1,[]
    m,cs=node
    ys=[evaluate(c,vals,marked) for c in cs]
    x=m*prod(y[0] for y in ys)-1
    paths={j:m*d for y in ys for j,d in y[2].items()}
    L=m*prod(y[1] for y in ys)+bool(paths)
    D=m*prod(y[3] for y in ys)
    rows=[p for y in ys for p in y[4]]+[x]
    return x,L,paths,D,rows
cnt=0
for _ in range(900):
    r=rng.randint(1,5); z=rng.randint(0,3)
    blocks=[block(rng.choices([2,8,10,20,50],k=rng.randint(1,3)),rng.choice([7,13,19,31,37]),rng.randint(2,4)) for _ in range(r)]
    actual=[b[0] for b in blocks]+[F(rng.choice([7,19,31,79])) for _ in range(z)]
    forest=list(range(r+z))
    for _ in range(rng.randint(0,9)):
        cs=[forest.pop(rng.randrange(len(forest))) for _ in range(rng.randint(0,min(3,len(forest))))]
        forest.append((rng.choice([2,8,10,20,50]),cs))
    act=[evaluate(t,actual,set()) for t in forest]
    Q=prod(t[0] for t in act); D=prod(t[3] for t in act)
    rows=[p for t in act for p in t[4]]
    Fout=prod(F(1)+1/F(p) for p in rows)
    assert Q*Fout==prod(actual)*D
    for _ in range(3):
        S={j for j in range(r) if rng.randrange(2)} or {0}
        G=prod(blocks[j][2] for j in S); P=prod(actual[j] for j in S)
        sv=[blocks[j][1] if j in S else p for j,p in enumerate(actual)]
        sh=[evaluate(t,sv,S) for t in forest]
        Z=prod(t[0] for t in sh)
        assert (G*Z).denominator==1 and (G*Z).numerator%2
        assert abs(Z)<=Q*Fout/P*F(5,2)**len(S)
        paths={j:d for t in sh for j,d in t[2].items()}
        for b in [2,5]:
            dep=min(val(F(blocks[j][3]*blocks[j][4]**blocks[j][5]*paths.get(j,1)),b) for j in S)
            assert val(G*(Q-Z),b)>=dep
        cnt+=1
# All selected denominators contain s, actual labels and multipliers avoid s.
pole=0
for s,word in [(3,[2,32]),(313,[2,2**155])]:
    for _ in range(150):
        r=rng.randint(1,5)
        blocks=[block(word,q,2) for q in rng.choices([7,13,19,31,37],k=r)]
        assert all(b[2]%s==0 for b in blocks)
        if any(b[0]%s==0 for b in blocks):continue
        actual=[b[0] for b in blocks]+[F(7)]
        sv=[b[1] for b in blocks]+[F(7)]
        forest=list(range(r+1))
        for __ in range(6):
            f=forest.copy()
            cs=[f.pop(rng.randrange(len(f))) for _ in range(rng.randint(1,min(3,len(f))))]
            m=rng.choice([2,8,20,50])
            if evaluate((m,cs),actual,set())[0]%s==0:continue
            forest=f+[(m,cs)]
        if any(evaluate(t,actual,set())[0]%s==0 for t in forest):continue
        Z=prod(evaluate(t,sv,set(range(r)))[0] for t in forest)
        G=prod(b[2] for b in blocks)
        assert val(Z,s)==-val(F(G),s)
        pole+=1
# Exact constants; P/G>12^r makes source-exponent branch impossible.
assert F(9,8)*(2+F(4,15))<3
for r in range(1,51):
    assert F(24,5)**r>3
# Weighted ordered sum exact.
for _ in range(300):
    l=[F(rng.randint(1,10),rng.randint(1,10)) for _ in range(rng.randint(1,20))]
    assert sum(l[j]*sum(l[:j+1]) for j in range(len(l)))==(sum(l)**2+sum(x*x for x in l))/2
print("PASS",cnt,"synthetic subset exterior cancellation, magnitude and path-valuation controls")
print("PASS",pole,"protected-prime pole addition controls")
print("PASS quotient constants and 300 exact weighted prefix identities")
print("LIMIT synthetic forests do not certify actual UPNs, absolute X cap or Lean")
