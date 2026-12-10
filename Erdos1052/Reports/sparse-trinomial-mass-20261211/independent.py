#!/usr/bin/env python3
"""Independent exact arithmetic controls (standard library only)."""
from itertools import product
from math import comb, gcd, lcm, isqrt
from fractions import Fraction

P=(3,5,11,13,19,29,37,53,59,61,67,83,101,107,131,139)
def prime(p): return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def orbit(p):
    x=2%p; n=1
    while x!=1: x=(2*x)%p; n+=1
    return n

def main():
    assert all(prime(p) and orbit(p)==p-1 for p in P)
    M=1
    for p in P:
        d=p-1
        while d%2==0: d//=2
        M=lcm(M,d)
    phi=M; d=M; p=2
    while p*p<=d:
        if d%p==0:
            phi=phi//p*(p-1)
            while d%p==0: d//=p
        p+=1
    if d>1: phi=phi//d*(d-1)
    assert (M,phi)==(326439087975,110702592000)
    assert Fraction(32768,phi)<Fraction(1,10**6)
    # Test geometric series directly, not binomial coefficient expansion.
    count=0
    for a,k,s,A in product(range(1,56,4),range(2,21),range(1,13),[1,2,7]):
        if s>=k: continue
        q=(1<<k)-(1<<s)+1
        B=(-A*pow(2,a,q))%q or q
        if (1<<k)<8*B: continue
        m=((A<<a)+B)//q; d=k-s
        J=(a+(8*A-1).bit_length()+d-1)//d
        z=Fraction((1<<s)-1,1<<k)
        T=Fraction(A*(1<<a),1<<k)*(1-z**(J+1))/(1-z)
        assert 0<m-T<Fraction(1,2)
        S=Fraction(0); I=0
        for j in range(J+1):
            for i in range(j+1):
                c=A*comb(j,i)*(-1)**(j-i); h=a-(j+1)*k+i*s
                S+=Fraction(c*(1<<h)) if h>=0 else Fraction(c,1<<(-h))
                if h>=0: I+=c*(1<<h)
        assert S==T and abs(m-I)<=A*(1<<(J+1))+1
        # Direct independent check of the divisor bound.
        u,r=divmod(a,k); delta=(1<<s)-1
        assert q<=delta**(2*u+1)*(A+B)**2
        count+=1
    # All residues of ell-1 modulo p-1: if nonzero, two zero hits in
    # 2(p-1) steps, else none. No primality conjecture.
    residues=0
    for p in P:
        for r in range(p-1):
            c=(pow(2,r,p)-1)%p
            x=(1+2*c)%p; hits=0
            for _ in range(2*(p-1)):
                hits+=int(x==0); x=(2*x-1)%p
            assert hits==(0 if r==0 else 2); residues+=1
    fermat=0
    for ell in range(3,513,2):
        d=(ell-1)&-(ell-1); F=(1<<d)+1
        for i in [2*d-2,4*d-2]:
            assert (1+pow(2,i+1,F)*(pow(2,ell-1,F)-1))%F==0
            fermat+=1
    # Exact cyclotomic test with both possible exponent patterns.
    for s in range(2,200):
        z=1<<s
        assert (z*z-z+1)*(z+1)==z**3+1
        w=1<<(s-1)
        assert (2*w*w-2*w+1)*(2*w*w+2*w+1)==4*w**4+1
    # Exponent arithmetic of the asymptotic cap and sieve margin.
    assert 2*Fraction(15,16)-1==Fraction(7,8)>Fraction(3,4)
    assert (1-Fraction(15,16))/2==Fraction(1,32)
    print(f'ORDERS={len(P)} M={M} PHI={phi} MASS_MARGIN=PASS')
    print(f'GEOMETRIC_DIVISOR_FIXTURES={count} RESIDUE_CONTROLS={residues} FERMAT_INCIDENCES={fermat} CYCLOTOMIC_IDENTITIES=396')
    print('PASS; finite regression only')
if __name__=='__main__': main()
