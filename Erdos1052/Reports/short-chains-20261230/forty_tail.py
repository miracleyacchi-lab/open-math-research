"""Infinite range for 40 terms. Fractions and outward rounding only."""
from tail import F, count, charges, R, UNIT, constant, accumulate, prod, factorial, ceildiv, root
from math import gcd
if not __debug__:raise RuntimeError("run with assertions enabled")
K=40
M=prod(p for p,b in charges if count(p,K)==p-1)
assert M==87460230
def far(start=81,j0=54,J=2400):
    # Discard chains containing any of the small primes among the first K terms.
    # There are at most len(charges) discarded chains, each with x-1 >= 2^start.
    scale=10**30
    d=300*R//2
    g=[UNIT]+[0]*d
    for p,b in charges:
        if M%p==0:continue
        nu=count(p,K)
        for i in range(d,b-1,-1):g[i]+=g[i-b]*nu//(p-nu)
    G=list(accumulate(g))
    exc=F(2*len(charges),1<<start)
    assert M*(1<<j0)<=1<<start
    v=0
    for j in range(j0,J):
        best=None
        for r in range(1,10):
            h=min(d,(j-r)*R//2)
            z=ceildiv(1388*scale*((1<<r)+1)*UNIT,1000*(1<<r)*G[h]*M)
            if best is None or z<best:best=z
        v+=best
    # Integral from 2^J in x-1. The previous intervals overlap this bound.
    h=12
    beyond=F(1388,1000)*F(9,8)*factorial(h)*constant(h)*F(200,69)**h/F((h-1)*(J-6)**(h-1))
    beyond+=F(8,1<<(J//2))
    print("M",M,"exception",exc,"finite sieve units 1e-30",v,"analytic x1e30 ceiling",-(-beyond*scale//1))
    return exc+F(v,scale)+beyond

def intervals():
    f=(root/'forty.log').read_text().splitlines()
    assert f[0]=='wheel 2744499642266140350385103310 parts 42456960 44470944 extra 837'
    assert f[-1]=='complete'
    assert f[1].startswith('near ') and f[1].endswith(' all excluded')
    L=[]
    for line in f[2:-1]:
        tag,t,c=line.split()
        assert tag=='below'
        L.append((int(t),int(c)))
    assert L[0]==(2**65,int(f[1].split()[1])) and L[-1][0]==2**81
    s=F(0)
    for (a,x),(b,y) in zip(L,L[1:]):
        assert a<b and x<=y
        s+=F(2*(y-x),a)
    return s+F(2*20,2**65)
if __name__=='__main__':
    far_sum=far()
    crt=intervals()
    print("CRT",crt)
    print("total times 1e15, ceiling",-(-(far_sum+crt)*10**15//1))
    assert far_sum+crt<=F(22968,10**15)
    assert (root/'forty_fast.log').read_bytes()==(root/'forty.log').read_bytes()
    # The same CRT exclusion applies for length >=60. Restart the infinite estimate at 2^65.
    K=60
    M=prod(p for p,b in charges if count(p,K)==p-1)
    assert M==16682776491810
    u=far(65,21,4800)
    print("length 60 total times 1e18, ceiling",-(-u*10**18//1))
    assert u<=F(8311,10**18)
