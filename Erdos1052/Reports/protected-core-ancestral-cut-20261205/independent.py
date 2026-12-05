"""Independent exact checks of the protected-core cut inequalities.
Local packet pairs need not extend to a complete exact balance E.
"""
from fractions import Fraction as F
from collections import Counter
from math import prod
import json


def factors(n):
    out = {}
    q = 2
    while q*q <= n:
        while n % q == 0:
            out[q] = out.get(q, 0) + 1
            n //= q
        q = 3 if q == 2 else q + 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def divisors(n):
    out = [1]
    for p, j in factors(n).items():
        out = [d*p**i for d in out for i in range(j+1)]
    return sorted(out)


def mu(n):
    fs = factors(n)
    return 0 if any(v > 1 for v in fs.values()) else (-1)**len(fs)


def phi(n):
    return prod((p-1)*p**(v-1) for p,v in factors(n).items())


def cyclo(beta, m, R):
    x = F(1)
    for d in divisors(R):
        x *= F(beta**(m*d)+1)**mu(R//d)
    assert x.denominator == 1
    return x.numerator


def ordinary(p):
    return p not in (2,5)


def forest(A):
    ff=factors(A)
    assert all(v == 1 for p,v in ff.items() if ordinary(p))
    roots=sorted(p for p in ff if ordinary(p)); children={}
    todo=list(roots)
    while todo:
        p=todo.pop()
        assert p not in children
        ff0=factors(p+1)
        assert all(v==1 for q,v in ff0.items() if ordinary(q))
        children[p]=sorted(q for q in ff0 if ordinary(q))
        todo.extend(children[p])
    assert abundance(children)<2
    return roots,children


def abundance(ps):
    return prod((F(p+1,p) for p in ps), start=F(1))


def test(beta,m,R,R0):
    gamma=7-beta; A=cyclo(beta,m,R); A0=cyclo(beta,m,R0)
    roots,ch=forest(A); roots0,ch0=forest(A0)
    assert not set(ch)&set(ch0)
    eps=mu(R//R0); assert roots0 or eps==-1
    r=min(factors(R//R0)); M=m*r; D=m*phi(R); D0=m*phi(R0)
    f=F(A,beta**D); g=F(A0,beta**D0)**eps
    assert abs(f-g)<F(3 if beta==5 else 6,beta**M)
    rows={p:factors(p+1) for p in ch}
    h={p:rows[p].get(beta,0) for p in ch}
    w={p:rows[p].get(gamma,0) for p in ch}
    c0=factors(A).get(gamma,0); c=c0+sum(w.values()); H=sum(h.values())
    assert A*abundance(ch)==beta**H*gamma**c
    def any_high(p,T):
        return h[p]>=T or any(any_high(q,T) for q in ch[p])
    ct=0
    for T in range(1,M+4):
        for U in ({p for p in ch if p+1>=beta**T}, {p for p in ch if any_high(p,T)}):
            L=set(ch)-U
            hU=sum(h[p] for p in U); hL=H-hU
            Cu=F(A)*abundance(U)/beta**hU
            assert Cu.denominator==1
            C=Cu.numerator
            frontier=[p for p in roots if p not in U]+[q for p in U for q in ch[p] if q not in U]
            assert C==gamma**(c0+sum(w[p] for p in U))*prod(frontier)
            assert C<=gamma**c*beta**hL
            V=Cu*beta**hU/beta**D; delta=abs(V-g); t=min(T,M)
            assert delta>0
            if beta==5:
                assert delta>=F(1,2*C*5**D0)
                assert delta<F(4*c+3,5**t)
                assert 5**t<2*(4*c+3)*C*5**D0
                assert t<D0+c+2+hL
            else:
                assert delta>=F(1,9*C*2**D0)
                assert delta<F(36*(t+1)**2,2**t)
                assert 2**t<324*(t+1)**2*C*2**D0
                assert t<D0+3*c+9+2*t.bit_length()+hL
            ct+=1
    if beta==5:
        counts=Counter(v for v in h.values() if 0<v<M)
        assert M<(D0+c+2)*prod(1+j for j in counts.values())
    return {'beta':beta,'m':m,'R':R,'R0':R0,'A':A,'A0':A0,'local_cross_charge':c,'own_charge':H,'roots':roots,'core_roots':roots0,'vertices':sorted(ch),'cut_checks':ct}

# Four locally valid binary subsource pairs from the recursive audit, and one
# five-source pair located by a separate small local search. The last pair's
# full source is NOT an exact balance; other factors can collide.
cases=[(2,2,3,1),(2,2,5,1),(2,6,3,1),(2,2,11,1),(5,1,15,1)]
results=[test(*case) for case in cases]
for beta in (2,5):
    for m in range(1,4):
        for R in (1,3,5,7,15,21,35,105):
            f=F(cyclo(beta,m,R),beta**(m*phi(R)))
            for R0 in divisors(R)[:-1]:
                r=min(factors(R//R0));g=F(cyclo(beta,m,R0),beta**(m*phi(R0)))**mu(R//R0)
                assert abs(f-g)<F(3 if beta==5 else 6,beta**(m*r))
for c in range(1,1001):
    assert 2*(4*c+3)*2**c<5**(c+2)
print(json.dumps({'cases':results,'binary_cut_checks':sum(x['cut_checks'] for x in results if x['beta']==2),'five_cut_checks':sum(x['cut_checks'] for x in results if x['beta']==5),'constant_checks':1000},sort_keys=True,indent=2))
