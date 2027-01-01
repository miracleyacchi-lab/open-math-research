"""Perturbation for the even-exponent rows outside 3. Replay earlier margins first."""
from rare import F, Q, M, L, L2, SCALE, Path, prod, terms, extra, lower_log, R
from seed23 import build
from outside import forest

def slack2():
    r = build(1<<18,23)
    p = F(prod(r),prod(q-1 for q in r))
    j = F(prod(r),prod(q-1 if q%3==1 else q+1 for q in r))
    v = list(map(int,Path("A23.txt").read_text().split()))
    w = [0]*M
    for t in terms(r,1024,1):
        w[t%M] += Q//t
    y = [(i,z) for i,z in enumerate(w) if z]
    return 2-p+j/3+F(min(sum(z*(2*SCALE-v[(a*i-1)%M]) for i,z in y)
                        for a,x in enumerate(v) if x),Q*SCALE)

if __name__ == '__main__':
    change = F(2,1<<24)
    assert F(1,257)+change/2 < F(1,256)
    ell2 = slack2()
    print("seed23 lambda2 floor x1e8",ell2*10**8//1)
    assert ell2>F(264,1000)
    # Compare the original runs rare.txt, seed23.txt, eleven.txt.
    assert min(433026,3394876,495020) > change*10**9
    assert L2 > L
    assert F(1,1<<18) < F(1,4111)
    b,one,many = extra(257)
    assert b==F(1,4111)
    for e,fee in [(1,one),(3,many)]:
        u = F(166,1000)-F(1,257**e)
        ell = L if e==1 else L-((2-L2)*257+2-L)/(257**2-1)
        g = lower_log(F(9,5))-F(1,256)-forest(R,5)+F(1,25)-F(1,125)-F(1,257**e)-u
        h2 = u*(u+b)/2
        h3 = h2*(u+2*b)/3
        h4 = h3*(u+3*b)/4
        m = u*ell-(2-ell)*(h2+h3+h4/(1-u))/(1-b*b)-F(10768167,10**9)-change-fee
        assert min(m,g)>0
        print("s=257 e>=",e,"log and crossing margins floor x1e9",*(x*10**9//1 for x in (g,m)))
    print("OK")
