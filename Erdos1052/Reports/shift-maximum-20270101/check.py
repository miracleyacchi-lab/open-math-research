from sympy import factorint
from math import prod

def audit(n):
    E=factorint(n)
    V=set(E)-{2}
    t={p:p**E[p] for p in V}
    rows={p:factorint(p**a+1) for p,a in E.items()}
    assert prod(p**a+1 for p,a in E.items())==2*n
    def reach(p,S):
        R={p}
        while True:
            W=R|({q for v in R for q in rows[v]}&S)
            if R==W:return R
            R=W
    def parts(S):
        R={p:reach(p,S) for p in S}
        while S:
            p=min(S)
            C={q for q in R[p] if p in R[q]}
            yield C
            S=S-C
    def inp(S):
        return prod(q**rows[p].get(q,0) for q in S for p in set(E)-S)
    def rec(S):
        I=inp(S)
        g=sum(len(set(rows[p])&S) for p in S)-len(S)+1
        if len(S)==1:
            assert g==0 and I==t[next(iter(S))]
            return 0
        p=min(S,key=t.get)
        assert t[p]<=len(S)*(I+1)
        children=list(parts(S-{p}))
        assert sum(sum(len(set(rows[v])&C) for v in C)-len(C)+1 for C in children)<g
        assert all(inp(C)<=I*(t[p]+1)//2 for C in children)
        d=1+max(rec(C) for C in children)
        assert d<=g
        assert max(t[v] for v in S)<=(I*(len(S)+1))**(2**d)
        return d
    print(n,[(sorted(S),inp(S),rec(S)) for S in parts(V)])

for n in [6,60,90,87360,146361946186458562560000]:
    audit(n)

from sympy import isprime, primerange
from sympy.ntheory.modular import crt
from math import isqrt
# m=2^4*3^2, t=19, m'=2736, D'=3400
a,M=map(int,crt([4,27,361],[1,8,18]))
r=a+M*(10**8//M+1)
while not isprime(r):
    r+=M
E=9*((r-1)//2)
s=next(p for p in primerange(3401,isqrt(r)) if (r+1)%p and pow(p,E,r)==r-1 and pow(p,E,r*r)!=r*r-1)
for p,h in [(2,5),(3,2),(19,1),(r,1),(s,0)]:
    mod=p**(h+1)
    v=3400*(r+1)*(pow(s,E,mod)+1)%mod
    assert v and v%p**h==0
assert 3400*(r+1)*(s+1)<2*2736*r*s
print(r,s,E)
