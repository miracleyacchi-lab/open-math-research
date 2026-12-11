from fractions import Fraction as F
from math import isqrt,prod,lcm

def prime(p):
    if p<2:return False
    return all(p%d for d in range(2,isqrt(p)+1))
pr=[p for p in range(2,10000) if prime(p)]
leaves=[]
for h in range(1,33):
    for w in range(21):
        if (h+w)%2==0:continue
        p=2**h*5**w-1
        if p<7 or any(p!=q and p%q==0 for q in pr):continue
        leaves.append(p)
assert len(leaves)==99
L=prod(F(p+1,p) for p in leaves)/(1-2*(F(5,4*2**32)+F(1,4*5**20)))
T=F(3,2)/(1+F(1,2**38))/(1+F(1,5**41))
base=[13,37,61,73,103,157,313,397]
roots=[487,1951]
for b,core,ext in [(487,base+[487],[823,997,1459,1993,2503,2539]),(1951,base+[1951,823,997,1459,1993,2503,2539,2557,2917,5077,5113],[12703,15607,15991,16381,20023,24979,31981,39019])]:
    U0=L*prod(F(p+1,p) for p in core+ext)
    caps=[]
    for r in range(2,9):
        U=U0*F(1000001,1000000)**r
        caps.append((r,(U.numerator*10**15+U.denominator-1)//U.denominator,U<T))
    assert all(ok for r,_,ok in caps if r<=6)
    print('rank_branch',b,'core',len(core),'extras',len(ext),'caps',caps)
assert 5**10>2**23 and 6**3<2*5**3 and 5**2<2**5
# Elementary local exponent arithmetic regression for beta=5 mod24 primes and small odd prime-power d.
def v(n,p):
    k=0
    while n%p==0:n//=p;k+=1
    return k
ct=0; lift=0; size=0
for beta in (5,29,53,101,173):
    assert prime(beta) and beta%24==5
    for q in (7,13,19,31,37,43,61):
        for j in range(1,3):
            m=q**(j-1);d=q*m;x=beta**m;Q=(beta**d+1)//(x+1)
            assert Q*(x+1)==beta**d+1
            assert v(Q-1,2)==v(q-1,2)+1 and v(Q-1,beta)==m
            ct+=1
            if q==beta:continue
            Lq=next(k for k in range(1,q) if pow(beta,k,q)==1)
            u=v(beta**(q-1)-1,q)
            Ld=Lq*q**max(0,j-u)
            assert pow(beta,Ld,d)==1
            assert all(pow(beta,Ld//p,d)!=1 for p in pr if Ld%p==0)
            lift+=1
            a=1
            while q**a<=2*lcm(2,Lq)**2:a+=1
            assert (2*lcm(2,Ld)**2<d)==(a<=j<=2*u-a)
            size+=1
print('local_prime_power_controls',ct,'order_lift',lift,'size_window',size)
print('PASS')
