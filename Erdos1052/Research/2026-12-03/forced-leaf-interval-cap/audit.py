#!/usr/bin/env python3
"""Exact arithmetic regression checks; the universal arguments are in README.md."""
from fractions import Fraction as F
from math import isqrt, prod
import json


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))


def mobius(n):
    s=1; p=2
    while p*p <= n:
        if n%p==0:
            n//=p; s=-s
            if n%p==0: return 0
        p+=1
    return -s if n>1 else s


def divisors(n): return [d for d in range(1,n+1) if n%d==0]


def rad(n): return prod(p for p in divisors(n) if prime(p))


def envelope(M):
    y=F(1,2**M); S=y**3/(1-y*y)
    return y, S


def gap(M,i,C):
    """No other leaf with exponent M+c, c<=C (C odd); missing edge at/before i."""
    y,S=envelope(M)
    alpha=1-F(3,4*2**i)
    beta=F(4,3*2**(C+1)) # sum_{c>=C+2 odd} 2^(1-c)
    # beta = 2^(1-(C+2))/(1-1/4) = 4/(3*2^(C+1))
    gamma=1-alpha-beta
    assert gamma >= 2*y
    L=(1+y)*(1-S)
    U=1/((1-alpha*y)*(1-beta*y))
    assert L>U


def run():
    out={"negative_normalizations":0,"forced_primary_leaves":0,
         "path_product_identities":0,"first_parent_envelopes":0,"positive_packet_envelopes":0,"odd_forced_run_envelopes":0,
         "even_collision_envelopes":0,"base_collision_congruences":0,
         "primorial_offset_divisors":0,"three_parent_envelopes":0,
         "mod11_parent_obstructions":0,"q3_multiplicity_controls":0}
    # Full Mobius normalized products, no factorizations of large cyclotomic labels.
    for b in (2,4,8,16,32):
        for d in range(3,122,2):
            r=rad(d); M=b*(d//r)
            if M<6 or mobius(r)!=-1: continue
            y,S=envelope(M)
            R=prod((1+y**j)**mobius(r//j) for j in divisors(r))
            assert (1-S)/(1+y)<=R<=1/((1+y)*(1-S))
            assert F(1,2)<R<1 and 1/R<1+2*y<F(4,3)
            out['negative_normalizations']+=1
    for M in range(6,162,2):
        y,S=envelope(M)
        assert (1+y)*(1-S)>1/(1-y/3)
        out['forced_primary_leaves']+=1
        gap(M,1,1); out['first_parent_envelopes']+=1
        assert (1+y)/(1-S)<F(64,63) and F(63,32)>F(313,160)
        out['positive_packet_envelopes']+=1
        # Exact product for a consecutive chain from ell; these controls permit composite labels.
        p0=2**(M+1)-1; p=p0; f=F(p+1,p)
        for i in range(1,25):
            assert p == 2**(M+i)-(2**i-1)
            alpha=1-F(3,4*2**i)
            q=8*p-1
            assert f*F(q+1,q-1)==1/(1-alpha*y)
            out['path_product_identities']+=1
            p=2*p-1; f*=F(p+1,p)
        for C in range(3,M-4,2):
            gap(M,C,C); out['odd_forced_run_envelopes']+=1
    for b in (2,4,8,16,32,64,128):
        i=2*b-2
        for c in range(3,40,2):
            M=b*c
            gap(M,i,i+1)
            out['even_collision_envelopes']+=1
            Fbase=2**b+1
            assert (1+pow(2,i+1,Fbase)*(pow(2,M,Fbase)-1))%Fbase==0
            # p_i>Fbase, so divisibility gives compositeness, not merely a residue screen.
            assert M>b and 2**(M+1)-1>Fbase
            out['base_collision_congruences']+=1
        # For the primorial sufficient condition, do not construct 2^M.
        Pb=prod(p for p in range(3,2*b,2) if prime(p))
        for c in range(3,2*b,2):
            p=next(p for p in range(3,c+1,2) if c%p==0 and prime(p))
            assert Pb%p==0 and (b*Pb+c)%p==0 and b*Pb+c>p
            out['primorial_offset_divisors']+=1
    for M in range(12,602,12):
        gap(M,3,3); out['three_parent_envelopes']+=1
        if M%5==3:
            # p_3=2^(M+4)-15
            assert (pow(2,M+4,11)-15)%11==0 and 2**(M+4)-15>11
            out['mod11_parent_obstructions']+=1
    for k in range(3,65):
        b=2**k
        for m in range(1,201):
            pure_possible=sum((b*pow(3,j-1,5))%5==2 for j in range(2,m+1))
            assert pure_possible<=(m+2)//4
            charged=m-pure_possible
            assert charged>=1+(3*(m-1))//4
            assert 3*m<=4*charged+2
            out['q3_multiplicity_controls']+=1
    print(json.dumps(out,indent=2,sort_keys=True))
if __name__=='__main__':run()
