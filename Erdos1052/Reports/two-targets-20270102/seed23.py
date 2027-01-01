"""Two exceptional primes, 5 and 23. Both exponents are at least three."""
import rare
from outside import (support, terms, forest, Q, SCALE, lower_log, F, Path, prod, gcd)


def build(bound, extra):
    allowed = {2, 5, extra}
    good = bytearray(bound+1)
    good[1] = 1
    for p in range(2,bound+1):
        if good[p]: continue
        if p not in allowed and (p%3 != 1 or good[(p+1)//2] != 1):
            code = 2
        else:
            code = 1
            allowed.add(p)
        for j in range(1,bound//p+1):
            # Multiples are marked composite; exact support follows inductively.
            good[p*j] = max(code,good[j]) if good[j] else 2
    return sorted(allowed - {2})


def main():
    R = build(rare.B,23)
    rare.R = R
    M = rare.M
    V = list(map(int,Path("A23.txt").read_text().split()))
    assert len(V)==M and all(0<x<=2*SCALE if gcd(i,M)==1 else x==0 for i,x in enumerate(V))
    rare.V = V
    rare.SMALL = tuple((t,Q//t) for t in terms(R,rare.H,2))
    P = F(prod(R),prod(q-1 for q in R))
    J = F(prod(R),prod(q-1 if q%3==1 else q+1 for q in R))
    rare.C = C = P/2+J/6
    w = [0]*M
    for t in terms(R,1<<28,2):
        w[t%M] += Q//t
    a = [(i,x) for i,x in enumerate(w) if x]
    d = [2*SCALE-v for v in V]
    ell = F(min(v*Q+sum(d[(i*j-1)%M]*x for j,x in a)
                for i,v in enumerate(V) if v), Q*SCALE)-2*C
    b = F(1,rare.B)
    f = forest(R,5) - F(1,25)+F(1,125)
    u = F(117,1000)
    g = lower_log(F(9,5))-F(1,256)-f-u
    h2 = u*(u+b)/2
    h3 = h2*(u+2*b)/3
    h4 = h3*(u+3*b)/4
    budget = u*ell-(2-ell)*(h2+h3+h4/(1-u))/(1-b*b)
    print("size, then ell forest log_margin budget floor x1e9", len(R),
          *(x*10**9//1 for x in (ell,f,g,budget)),flush=True)
    assert len(R)==1771 and 0<ell<2 and g>0
    cost = rare.start()
    print("cost and budget-cost floor x1e9",*(x*10**9//1 for x in (cost,budget-cost)),flush=True)
    assert cost<budget
    print("OK")


if __name__=='__main__':
    main()
