#!/usr/bin/env python3
"""Independent exact congruence controls for the two signed layer witnesses."""
from math import gcd,prod,isqrt
import json

def primes(B):
    a=bytearray(b'\1')*(B+1);a[:2]=b'\0\0'
    for p in range(2,isqrt(B)+1):
        if a[p]:a[p*p:B+1:p]=b'\0'*((B-p*p)//p+1)
    return [p for p in range(3,B+1,2) if a[p] and p!=5]

def val(n):
    assert n
    v=0
    while n%5==0:v+=1;n//=5
    return v

def nmod(f,M):
    chi=1 if f%8 in (1,7) else -1
    return (pow(2,f,M)-chi*pow(2,(f+1)//2,M)+1)%M

def normalized(f,M):
    z=pow(4,f,5*M)+1
    assert z%5==0
    return (z//5)%M

layers=0;pos=0;weak=0;strong=0;minchecks=0;order_checks=0
for q in primes(10000):
    u=val(q-1);M=5**(u+3)
    if q%4==1:
        for w in range(1,u+2):
            assert pow(5,w,q)!=1  # not necessary for main theorem; true by size & q mod5^u
            order_checks+=1
    for j in range(1,7):
        d=q**j;x=d//q
        Q=normalized(d,M)*pow(normalized(x,M),-1,M)%M
        B=nmod(d,M)*pow(nmod(x,M),-1,M)%M
        C=Q*pow(B,-1,M)%M
        if q%4==1 and u>=1:
            assert val(B-1)==u+1 and val(C-1)==u
            pos+=1
            for w in range(2,u+2,2):
                # Use direct modular inverse for the least possible J in 1 mod6
                # satisfying 6d | 5^w J-1. It may not be a squarefree child product.
                N=6*d
                assert gcd(5,N)==1
                J=pow(5**w,-1,N)
                assert J%6==1
                assert 25*J>24*d  # since J>=d-(d-1)/5^w
                if w==u+1:
                    assert u%2==1
                    L=(5**w*J-1)//N
                    assert (6*L+1)%5**u==0 and 6*L+1>=5**(u+1)
                else:
                    assert d%5**w==1
                minchecks+=1
            weak+=1
        if q%4==1 and q%5 in (2,3):
            assert val(B-1)==1 and C%5 in (2,3)
            strong+=1
        if q%4==3 and q%5 in (1,4):
            assert B%5 in (2,3) and C%5 in (2,3)
            strong+=1
        if q%20 in (1,11,13,17,19):
            assert q%3!=0
            # Integer consequences of the two distinct child products.
            assert 6*d+1>d and 25*(6*d+1)*24*d>125*d*d  # > 5 d^2
            layers+=1
print(json.dumps(dict(double_layer_controls=layers,positive_u_signed_pairs=pos,weak_second_layer=weak,two_zero_charge_layer_controls=strong,minimal_child_congruences=minchecks,order_controls=order_checks),sort_keys=True,indent=2))
