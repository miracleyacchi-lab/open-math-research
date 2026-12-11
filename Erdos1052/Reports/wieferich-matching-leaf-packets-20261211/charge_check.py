#!/usr/bin/env python3
"""Exact modular regression for the Wieferich matching proof.
Controls include synthetic integer products, not unitary-perfect solutions.
"""
from fractions import Fraction
from math import gcd, isqrt


def primes(n):
    return [p for p in range(2,n+1) if all(p%j for j in range(2,isqrt(p)+1))]


def valpow(b,q):
    assert b%q
    m=1
    while pow(b,q-1,q**(m+1))==1:
        m+=1
    return m


def order(b,q):
    x=q-1
    for r in primes(isqrt(x)+1):
        while x%r==0 and pow(b,x//r,q)==1:
            x//=r
    # remaining prime factors, or small inputs, handled by exact trial factors
    n=x; r=2; fac=[]
    while r*r<=n:
        if n%r==0:
            fac.append(r)
            while n%r==0:n//=r
        r+=1
    if n>1:fac.append(n)
    for r in fac:
        while x%r==0 and pow(b,x//r,q)==1:x//=r
    assert pow(b,x,q)==1
    return x


def mu(n):
    k=0;p=2
    while p*p<=n:
        if n%p==0:
            n//=p;k+=1
            if n%p==0:return 0
        p+=1
    return (-1)**(k+(n>1))


def divisors(n):return [d for d in range(1,n+1) if n%d==0]


def mobius_eval(v,x,mod):
    y=1
    for f in divisors(v):
        s=mu(v//f)
        if s:
            term=(pow(x,f,mod)+1)%mod
            if gcd(term,mod)!=1: return None
            y=y*(term if s==1 else pow(term,-1,mod))%mod
    return y


def derivative(v,b):
    return sum((mu(v//f)*Fraction(f*b**f,b**f+1) for f in divisors(v)),Fraction())


def quotient(q,j,b,mod):
    return (pow(b,q**j,mod)+1)*pow((pow(b,q**(j-1),mod)+1)%mod,-1,mod)%mod


def test_linear():
    rows=prodchecks=sourcechecks=unequal=0
    Q=[q for q in primes(1000) if q>=7]+[1093,3511,20771,40487,53471161]
    for q in Q:
        assert all(q%r for r in primes(isqrt(q)))
        u2,u5=(valpow(b,q) for b in (2,5));u=min(u2,u5);M=q**(2*u)
        unequal+=u2!=u5
        f={b:(pow(b,q-1,M)-1)//q**u for b in (2,5)}
        rr={b:order(b,q) for b in (2,5)}
        for b in (2,5):
            for n in (1,2,3,5,17,q,q+1):
                z=n*rr[b]
                assert ((q-1)*(pow(b,z,M)-1)-z*(pow(b,q-1,M)-1))%M==0
                rows+=1
        # product of several valid residue rows; not actual prime leaves
        for k in (1,2,3,7,11):
            A=sum(rr[2]*(i+1) for i in range(k)); W=sum(rr[5]*(i+2) for i in range(k))
            p=1
            for i in range(k):
                p=p*(2*pow(2,rr[2]*(i+1),M)-1)%M
                p=p*(2*pow(5,rr[5]*(i+2),M)-1)%M
            assert ((q-1)*(p-1)-2*q**u*(A*f[2]+W*f[5]))%M==0
            prodchecks+=1
        Q1=quotient(q,1,5,M)
        assert (6*(Q1-1)-5*(pow(5,q-1,M)-1))%M==0
        sourcechecks+=1
    print('linear_rows',rows,'product_controls',prodchecks,'prime_packet_controls',sourcechecks,'unequal_valuations',unequal)


def test_taylor():
    n=0
    for q in [p for p in primes(200) if p>=7]+[1093,3511,53471161]:
        for v in (1,3,5,7,9,11,13,15,21,25,27,35,49):
            if v%q==0:continue
            u=valpow(5,q);M=q**(2*u)
            a=mobius_eval(v,5,M);b=mobius_eval(v,pow(5,q,M),M)
            if a is None or b is None or gcd(a,M)!=1:continue
            D=derivative(v,5);assert D>0 and gcd(D.denominator,M)==1
            r=D.numerator*pow(D.denominator,-1,M)%M
            assert (b*pow(a,-1,M)-1-r*(pow(5,q-1,M)-1))%M==0
            n+=1
    print('fixed_multiplier_Taylor_controls',n)


def test_lift():
    n=0
    for q in (7,13,19,31,37,43):
        for u in (1,2,3,4):
            # Synthetic base with specified lifting valuation; not an actual source prime.
            for b in (1+q**u,1+2*q**u,1+3*q**u):
                assert valpow(b,q)==u
                f=(pow(b,q-1,q**(2*u))-1)//q**u
                M=q**(2*u)
                for j in range(1,u+1):
                    Q=quotient(q,j,b,M)
                    assert ((b+1)*(Q-1)-b*q**(u+j-1)*f)%M==0
                    n+=1
    print('synthetic_prime_power_lift_controls',n)


def test_constants():
    assert 5**10>2**23 and 5**2<2**5
    assert Fraction(5,46)+Fraction(1,128)<Fraction(1,8)
    # At sqrt(d)=64: (1/20-5/8192)*d-3*sqrt(d)-3>0;
    # polynomial increasing thereafter, no reliance on numerical sampling.
    c=Fraction(1,20)-Fraction(5,8192)
    assert c*4096-3*64-3>0 and 2*c*64>3
    assert Fraction(11,12)+Fraction(5,3*4096)<1
    print('exact_constant_checks PASS')


if __name__=='__main__':
    test_linear();test_taylor();test_lift();test_constants();print('PASS')
