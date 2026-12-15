from fractions import Fraction as Q
from itertools import product
from math import prod
from sympy import factorint, divisors

KNOWN=(6,60,90,87360,146361946186458562560000)

def forest(b,g,S):
    P=set(); todo=[int(p) for p in factorint(b**g+1) if p not in S]
    while todo:
        p=todo.pop()
        assert p not in P
        P.add(p)
        todo.extend(int(r) for r in factorint(p+1) if r not in S)
    C={r:sum(int(factorint(z).get(r,0)) for z in [b**g+1]+[p+1 for p in P]) for r in S}
    A=Q(b**g+1,b**g)*prod(Q(p+1,p) for p in P)
    assert A==prod(Q(r)**(C[r]-(g if r==b else 0)) for r in S)
    return P,C,A

checks=0
for n in KNOWN:
    fac={int(p):int(f) for p,f in factorint(n).items()}
    S={2}|{p for p,f in fac.items() if f>1}
    covered=set(); overall=Q(1)
    for b in S:
        f=fac[b]; P,C,A=forest(b,f,S)
        assert not (covered & P); covered |= P; overall *= A
        ds=[int(g) for g in divisors(f) if (f//g)%2]
        for g in ds:
            for h in ds:
                if h%g: continue
                Pg,Cg,Ag=forest(b,g,S); Ph,Ch,Ah=forest(b,h,S)
                assert Pg<=Ph and Ph<=P
                for p in Ph-Pg: assert not (set(factorint(p+1)) & Pg)
                assert all(Ch[r]>=Cg[r] for r in S)
                ratio=Ah/Ag; beta={r:Ch[r]-Cg[r]-((h-g) if r==b else 0) for r in S}
                assert ratio==prod(Q(r)**beta[r] for r in S)
                assert all(2**abs(z)<=b**(h-g)*max(Q(1),ratio) for z in beta.values())
                if b!=2 and h>g: assert ratio!=1
                checks+=1
    assert covered==set(fac)-S and overall==2
print('known UPN source/divisor interval checks:',checks)
assert forest(2,2,{2})[2]==forest(2,6,{2})[2]==2
print('known equal pure extension 60 -> 87360 (g=2 boundary): OK')
assert Q(32,45)<Q(59,64)
for g in range(3,100):
    x=Q(1,2**g)
    assert Q(2,3)/(1-x/2)<=Q(32,45)<Q(59,64)<=1-x/2-x*x
print('pure-tail exact rational checks: 97')
checks=0
for R in [(3,),(3,5),(5,7),(3,7,11)]:
    a0=2*prod(R)
    p=int(min(factorint(a0+1)))
    orders=[]
    for r in R:
        d=1
        while pow(r,d,p)!=1: d+=1
        orders.append(d)
    for u in product(range(7),repeat=len(R)):
        a=a0*prod(r**k for r,k in zip(R,u))
        t=prod(r**((-k)%d) for r,k,d in zip(R,u,orders))
        g=a*t; h=g*R[0]
        assert (g+1)%p==0 and (h//g)%2==1
        assert t<=prod(r**(d-1) for r,d in zip(R,orders))
        checks+=1
print('modular correction checks:',checks)
assert Q(3,2)*30**5*23*Q(7,10)*Q(161,100)<10**9
print('Matveev coefficient for 2,5 rational upper check: OK')
