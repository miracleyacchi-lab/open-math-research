from fractions import Fraction as F
from itertools import combinations
from math import prod, gcd

examples=[{2:1,3:1},{2:2,3:1,5:1},{2:1,3:2,5:1},{2:6,3:1,5:1,7:1,13:1},{2:18,3:1,5:4,7:1,11:1,13:1,19:1,37:1,79:1,109:1,157:1,313:1}]
def isprime(p):return p>=2 and all(p%d for d in range(2,int(p**.5)+1))
for ex in examples:
    a=ex[2]; S={p for p in ex if p!=2 and ex[p]>=2}; P={p for p in ex if p!=2 and ex[p]==1}
    assert all(isprime(p) for p in ex)
    assert prod(p**v+1 for p,v in ex.items())==2*prod(p**v for p,v in ex.items())
    children={p:{c for c in P if (p+1)%c==0} for p in P}
    mult={p:(p+1)//prod(children[p]) for p in P}
    assert all(sum(c in children[p] for p in P)<=1 for c in P)
    def anc(p):
        while mult[p]==2 and len(children[p])==1:p=next(iter(children[p]))
        return p
    sizes={p:sum(anc(c)==p for c in P) for p in P if anc(p)==p}
    assert all(c<=p-1 for p,c in sizes.items())
    xs=sorted(p**v for p,v in ex.items() if p!=2)
    Ftot=prod((1+F(1,x) for x in xs),start=F(1))
    assert Ftot==F(2*2**a,2**a+1)
    C=25 if S=={5} else 12*3**len(S)+len(S)
    R=1; pref=F(1)
    for j in range(len(xs)+1):
        assert 2-pref>=F(1,R)
        assert 2-pref<=F(2,2**a+1)+2*sum((F(1,x) for x in xs[j:]),F(0))
        if 2**a>=8*R:assert j<len(xs) and xs[j]<=(8*C*R)**2
        if j<len(xs):R*=xs[j];pref*=1+F(1,xs[j])
    for U in xs:
        A=sum(p<=U for p in sizes)+sum(p**ex[p]<=U for p in S)
        L=sum(p<=U and not children[p] for p in P)
        K=sum(p<=U and bool(children[p]) and mult[p]!=2 for p in P)
        Rcnt=sum(p**ex[p]<=U for p in S)
        assert A<=Rcnt+2*L+K
print('known UPN forest/prefix/local counts: 5 PASS')
# CRT sieve residues and multiplicative local weights, by exhaustive residues.
ps=[2,3,5,7,11]; n=0
for b in range(2,42,2):
    for j in range(1,4):
        for ds in combinations(ps,j):
            d=prod(ds); got=sum(u*(b*u-1)%d==0 for u in range(d)); want=prod(1 if b%p==0 else 2 for p in ds)
            assert got==want and 3**j*want<=d**3;n+=1
print('CRT sieve residue/error certificates:',n,'PASS')
# Rational bound on Euler weight ratio for each prime, including 2.
for b in range(2,100,2):
    for p in ps:
        nu=1 if b%p==0 else 2
        assert F(p,p-nu)>=F(p,p-1)**2*(F(p-1,p) if b%p==0 else 1)
print('Euler local comparison: 245 PASS')
# Chain obstruction by modular order (not an assertion of primality of intermediate vertices).
ps2=[p for p in range(3,300,2) if isprime(p)]
for p in ps2:
    j=1
    while pow(2,j,p)!=1:j+=1
    assert j<=p-1 and (2**j*(p-1)+1)%p==0
print('regular chain terminal congruence:',len(ps2),'PASS')
# B_j recurrence and exact threshold for small j.
for C in (12,25,37,110):
    B=1
    for j in range(5):
        assert B==(8*C)**(3**j-1)
        B=(8*C)**2*B**3
print('explicit recurrence: 20 PASS')
print('ALL PASS')
