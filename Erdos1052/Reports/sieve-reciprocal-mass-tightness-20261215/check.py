from fractions import Fraction as Q
from math import gcd, prod, isqrt

def fac(n):
    f={}; p=2
    while p*p<=n:
        while n%p==0: f[p]=f.get(p,0)+1; n//=p
        p+=1
    if n>1:f[n]=1
    return f

def phi(n):return prod((p-1)*p**(k-1) for p,k in fac(n).items())
def tau(n):return prod(k+1 for k in fac(n).values())
def h(m,z):return sum((Q(1,n) for n in range(1,z+1) if gcd(m,n)==1),Q(0))
counts=[0,0,0,0]
for m in range(2,62,2):
    for z in [1,2,3,4,9,16,25,36,64]:
        J=sum((prod(Q(2,p-2) for p in fac(d)) for d in range(1,z+1) if gcd(d,m)==1 and all(k==1 for k in fac(d).values())),Q(0))
        T=sum((Q(tau(n),n) for n in range(1,z+1) if gcd(n,m)==1),Q(0))
        assert J>=T>=h(m,isqrt(z))**2
        assert h(m,z)>=Q(phi(m),m)*h(1,z)
        counts[0]+=1
    for d in [3,5,7,11,15,21,35,105]:
        if gcd(m,d)!=1:continue
        rho=2**len(fac(d))
        assert sum(n*(m*n-1)%d==0 for n in range(d))==rho
        N=43; x=17
        A=sum(n*(m*n-1)%d==0 for n in range(x+1,x+N+1))
        assert abs(Q(A)-Q(N*rho,d))<=rho
        counts[1]+=1
for q in range(3,201,2):
    assert Q(2*q-1,(q-1)**2)<=Q(2,q-2)
    assert Q(q*q,(q-1)**3)<=Q(4,q)
    counts[2]+=1
for R in [[],[3],[5],[3,5],[5,7,11]]:
    from itertools import product
    M=Q(0)
    for h0 in range(1,7):
        for ws in product(range(5),repeat=len(R)):
            m=2**h0*prod(q**w for q,w in zip(R,ws))
            M+=Q(m,phi(m)**2)
    assert M<=4*prod(1+Q(q*q,(q-1)**3) for q in R)
    counts[3]+=1
print('denominator, CRT, local, Euler:',*counts)
