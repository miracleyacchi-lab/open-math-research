"""v_3=2, 5 and 11 repeated to odd exponents >= 7. Force repeated 7."""
from outside import (terms, Q, SCALE, lower_log, F, Path, prod, gcd, log_up)
from three import prime

B, T, M = 1<<16, 1<<25, 385


def build(seed):
    permitted = {2,5,11}
    if seed:
        permitted.add(seed)
    good = bytearray(B+1)
    good[1] = 1
    for p in range(2,B+1):
        if good[p]: continue
        if p in permitted or (p!=7 and p%3==1 and good[(p+1)//2]==1):
            permitted.add(p)
            code = 1
        else:
            code = 2
        for j in range(1,B//p+1):
            good[p*j] = max(code,good[j]) if good[j] else 2
    return sorted(permitted-{2})


def forest(R):
    children = {p: [] for p in R}
    roots = []
    for p in R:
        q = next((q for q in reversed(R) if (p+1)%q==0),None)
        if q is None:
            roots.append(p)
        else:
            children[q].append(p)
    value = {}
    for q in reversed(R):
        simple = log_up(q)+max([0]+[value[p] for p in children[q] if (p+1)%(q*q)])
        repeat = -(-Q//(q**(7 if q in (5,11) else 3))) + sum(value[p] for p in children[q])
        value[q] = repeat if q in (5,11) else max(simple,repeat)
    return F(sum(value[q] for q in roots),Q)


def check(seed):
    R = build(seed)
    V = list(map(int,Path("S%d.txt"%seed).read_text().split()))
    assert len(V)==M and all(0<v<=2*SCALE if gcd(i,M)==1 else v==0 for i,v in enumerate(V))
    P = F(prod(R),prod(q-1 for q in R))
    J = F(prod(R),prod(q-1 if q%3==1 else q+1 for q in R))
    C = P/2+J/6
    Cm = P/2-J/6
    w = [0]*M
    small = 0
    for t in terms(R,T,2):
        w[t%M] += Q//t
        if t>B+1 and pow(2,t-2,t-1)==1:
            small += -((-Q*V[(t-1)%M])//(SCALE*(t-2)))
    cost = F(small,Q)+2*(1+F(2,T))*(C-F(sum(w),Q))
    v = [0]*M
    for t in terms(R,65536,1):
        v[t%M] += Q//t
    def slack(a,c,first):
        y = [(i,x) for i,x in enumerate(a) if x]
        return F(min((val if first else 2*SCALE)*Q
                     +sum(x*(2*SCALE-V[(i*j-1)%M]) for j,x in y)
                     for i,val in enumerate(V) if val),Q*SCALE)-2*c
    ell = min(slack(w,C,True),slack(v,Cm,False))
    b = F(1,B) if seed else F(1,97)
    u = F(122,1000) if seed else F(185,1000)
    E = cost+F(2,1<<24)+(0 if seed else F(2,96))
    h2 = u*(u+b)/2
    h3 = h2*(u+2*b)/3
    h4 = h3*(u+3*b)/4
    margin = u*ell-(2-ell)*(h2+h3+h4/(1-u))/(1-b*b)-E
    gap = lower_log(F(9,5))-F(1,256)-forest(R)-F(log_up(7),Q)-u
    print(seed,len(R),"ell E crossing log floor x1e9",*(x*10**9//1 for x in (ell,E,margin,gap)))
    assert 0<ell<2 and min(margin,gap)>0


if __name__=='__main__':
    assert [p for p in range(7,97) if prime(p) and p%3==1 and (p+1)%7==0]==[13]
    for seed in (0,13):
        check(seed)
    print("OK")
