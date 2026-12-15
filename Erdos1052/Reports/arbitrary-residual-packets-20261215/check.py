"""Finite algebraic controls only; no unrestricted X cap certified."""
from math import gcd, prod
from functools import lru_cache
from random import Random
from sympy import factorint, totient, cyclotomic_poly, Symbol
z=Symbol('z')
@lru_cache(None)
def divisors(n):
    return tuple(i for i in range(1,n+1) if n%i==0)
@lru_cache(None)
def phi(n): return int(totient(n))
@lru_cache(None)
def coeff(m):
    return tuple(int(c) for c in cyclotomic_poly(m,z,polys=True).all_coeffs())
def homog(m,x,y):
    c=coeff(m); D=len(c)-1
    return sum(a*x**(D-i)*y**i for i,a in enumerate(c))
def cyc(m,x): return homog(m,x,1)
def order(a,p):
    a%=p; assert a
    n=p-1
    for q in factorint(n):
        q=int(q)
        while n%q==0 and pow(a,n//q,p)==1: n//=q
    return n

# Degree and group identities, no reliance on primality.
groups=0
for u in range(1,252,2):
    for v in divisors(u):
        M=u//v
        orig={l:cyc(2*l,2) for l in divisors(u)}
        for m in divisors(M):
            ls=[l for l in divisors(u) if l//gcd(l,v)==m]
            assert sum(phi(l) for l in ls)==v*phi(m)
            assert prod(orig[l] for l in ls)==cyc(2*m,2**v)
            groups+=1
print("PASS reduced-index degree and group identities",groups,flush=True)

rng=Random(1052)
controls=nontrivial=threshold=wide=zero=0
for b,n0,umax in [(2,1,45),(5,4,11)]:
    for u in range(3,umax+1,2):
        N=n0*u
        for n in (n0*v for v in divisors(u)[:-1]):
            A=b**n+1
            Q=(b**N+1)//A
            fq=factorint(Q)
            if gcd(A,Q)!=1 or any(m!=1 for m in fq.values()): continue
            primes=list(map(int,fq))
            for d in range(N-n+1):
                j=(-d)%n
                kap=d+j
                if kap>=N: continue
                eps=(-1 if (kap//n)%2==0 else 1)
                y=eps*b**j
                g=gcd(N,kap); M=N//g; lam=kap//g
                B=b**g
                S={m:cyc(2*m,B) if m>1 else (B+1)//A for m in divisors(M)}
                assert prod(S.values())==Q
                assert gcd(M,lam)==1
                Z0=(1+eps*b**kap)//A
                assert A*Z0==1+eps*b**kap
                # Random controls and controls explicitly forcing a full prime
                # or a subset of primes to be untouched.
                ks=[0,1,-1,2,-2,rng.randrange(-20,21)]
                Pforced=prod(p for p in primes if rng.randrange(2))
                for P in primes+[Pforced]:
                    if P>1: ks.append((-Z0)*pow(b**d,-1,P)%P)
                for k in ks:
                    U=y+k*A
                    Z=Z0+k*b**d
                    if not Z: continue
                    assert A*Z-1==b**d*U
                    P=gcd(Q,Z)
                    R=sum(Z%p!=0 for p in primes)
                    V=abs(U)+abs(y)
                    assert gcd(S[1],Z)==gcd(S[1],k)
                    for m,Sm in S.items():
                        Pm=gcd(P,Sm)
                        if m==1: assert k%Pm==0
                        else:
                            C=homog(m,U,y)
                            assert C%Pm==0 and C
                            assert abs(C)<=V**phi(m)
                            assert Sm>(B-1)**phi(m)
                            assert Sm//Pm*V**phi(m)>(B-1)**phi(m)
                        for p in primes:
                            if Pm%p==0:
                                assert order(B,p)==2*m
                                assert order(U*pow(y,-1,p)%p,p)==m
                                nontrivial+=1
                    if k==0:
                        assert all(gcd(P,Sm)==1 for m,Sm in S.items() if m>1)
                        zero+=1
                    else:
                        a=U**M-y**M
                        assert a and a%(A*P)==0
                        assert (Q//P)*(abs(U)**M+abs(y)**M)>=b**N+1
                        if V<=B-1:
                            assert R>=len(S)-1+(g>n)
                            threshold+=1
                        if R<len(S)-1+(g>n):
                            assert V>B-1
                            wide+=1
                    # Finer degree budgets when n=n0.
                    if k!=0 and n==n0:
                        B0=b**n0
                        for m in S:
                            ell=[l for l in divisors(u) if l>1 and l//gcd(l,g//n0)==m]
                            full=[l for l in ell if P%cyc(2*l,B0)==0]
                            w=sum(phi(l) for l in full)
                            if m>1:
                                assert (B0-1)**w<V**phi(m)
                            else:
                                assert (B0-1)**w<=abs(k)
                    controls+=1
print("PASS arbitrary residual controls",controls,"nontrivial prime-order tests",nontrivial,flush=True)
print("PASS zero displacement",zero,"below-group threshold",threshold,"forced wide residual",wide,flush=True)
for n in range(1,41):
    for g in range(n+1,n+41):
        for j in (0,n-1):
            # A/(5^g-1-5^j) <= 2*5^(n-g), integer cross-multiplied
            assert (5**n+1)*5**g<=2*5**n*(5**g-1-5**j)
print("PASS exponential-envelope constants",40*40*2)
print("Finite algebraic controls only; no unrestricted X cap certified.")
