"""Proof for a single factor 11, using the baseline of rare.py."""
from rare import F, Q, adjusted, test, terms, R, L, C, SMALL, lower_log
from outside import forest

EXACT = tuple((t,Q//t) for t in terms(R,4096,2))


def repeated43():
    b = F(1,601)
    total = F(0)
    for j,K in enumerate([1<<22,1<<16,256,256],1):
        a = 43**j
        used = part = 0
        for t in terms(R,K,2):
            used += Q//t
            q = a*t-1
            if q == 85 or not test(q):
                continue
            assert q>=601
            part += adjusted(q,EXACT if t<=4096 else SMALL)
        total += F(part,Q)+2*(C-F(used,Q))/(a-1)
    total += 2*C * F(1,43**4*42) * F(43**5,43**5-1)
    return b,total


def check():
    # rare.py must be run first for the upper bound on the common term.
    F0 = forest(R,5)-F(1,25)+F(1,5**7)
    base = F(10768167,10**9)
    assert sorted(t*11-1 for t in terms(R,27,1))==[43,109,175]
    assert sorted(t*43-1 for t in terms(R,13,2))==[85,343]
    b,fee = repeated43()
    first = max(F(2,306),F(adjusted(109,EXACT),Q))
    for kind,b,cost,e,u,ell in [
        ("absent", F(1,109), first, 0,F(92,1000),L),
        ("simple", b, F(2,600),1,F(69,1000),L),
        ("repeated", b, fee,3,F(92,1000),L-(2-L)/42)]:
        g = lower_log(F(9,5))-F(1,2**18)-F0-(F(1,43**e) if e else 0)-u
        g -= F(1,11)-F(1,2*11**2)+F(1,3*11**3)
        h2 = u*(u+b)/2
        h3 = h2*(u+2*b)/3
        h4 = h3*(u+3*b)/4
        margin = ell*u-(2-ell)*(h2+h3+h4/(1-u))/(1-b*b)-base-cost
        print(kind,"fee log_margin crossing_margin floor x1e9",*(x*10**9//1 for x in (cost,g,margin)))
        assert min(margin,g)>0
    print("OK")


if __name__=='__main__':
    check()
