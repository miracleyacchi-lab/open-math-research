#!/usr/bin/env python3
"""Independent exact root/order and bound-constant controls."""
from math import prod, isqrt
from fractions import Fraction
import json

B=100000
s=bytearray(b'\1')*(B+1); s[0:2]=b'\0\0'
for p in range(2,isqrt(B)+1):
    if s[p]: s[p*p:B+1:p]=b'\0'*((B-p*p)//p+1)
pr=[p for p in range(2,B+1) if s[p]]
def fact(n):
    a=[]
    for p in pr:
        if p*p>n:break
        while n%p==0:a.append(p);n//=p
    if n>1:a.append(n)
    return a

def divisors(n):
    z={1}
    for q in fact(n):z|={q*d for d in z}
    return sorted(z)

def order(a,p):return next(d for d in divisors(p-1) if pow(a,d,p)==1)

def v(n,q):
    assert n>0
    k=0
    while n%q==0:k+=1;n//=q
    return k

counts={'binary_even_order':0,'binary_order_div4':0,'five_even_order':0,'five_mixed':0,'five_pure':0,'prime_power_divisibilities':0}
for p in pr:
    if p in (2,5):continue
    h=v(p+1,2);w=v(p+1,5);J=(p+1)//(2**h*5**w)
    for base in (2,5):
        o=order(base,p)
        if o%2:continue
        N=o//2
        if base==2:
            counts['binary_even_order']+=1
            assert h<=2
            if o%4==0:
                counts['binary_order_div4']+=1
                assert h==1
            z=w;beta=5;A=2**(h-1)*J
        else:
            counts['five_even_order']+=1
            if w:
                counts['five_mixed']+=1
                assert h==1
                z=w;beta=5;A=J
            else:
                counts['five_pure']+=1
                z=h-1;beta=2;A=J
        assert A*beta**z==(p+1)//2 and A<=2*J
        for q in set(fact(N)):
            assert v(A*beta**z-1,q)>=v(N,q)
            assert (A%q)!=0
            if z:assert beta%q!=0
            counts['prime_power_divisibilities']+=1

r=json.load(open('audit.json')); checked=0
for item in r['packets']:
    base,N,n=item['base'],item['N'],item['degree']
    P=item['roots'];c=item['source_five'];Q=item['Q'];J=1;H=W=0
    assert all(pow(base,N,p)==p-1 for p in P)
    assert all(all(pow(base,2*N//q,p)!=1 for q in set(fact(2*N))) for p in P)
    assert prod(P)*5**c==Q
    for p in P:
        m=p+1;h=w=0
        while m%2==0:m//=2;h+=1
        while m%5==0:m//=5;w+=1
        J*=m;H+=h;W+=w
    assert (J,H,W)==(item['J'],item['H'],item['W'])
    num=2**H*5**(W+c)*J;den=base**n
    assert num!=den
    assert Fraction(num,den)==Fraction(item['value'])
    # Check exact finite-product upper bound for the actual root minimum.
    if P:
        f=Fraction(prod(p+1 for p in P),prod(P))
        assert f<2
        assert f-1<=Fraction(2*len(P),min(P)+1)
    assert H<4*N and W+c<4*N
    checked+=1
# Recompute the examples using a binary-length loop rather than int.bit_length.
def bits(x):
    n=0
    while x:x//=2;n+=1
    return n

def bound(q,K,T):
    L=2+bits(K);C=10**13*q*L;D=10**14*L*(1+T+bits(q))
    return 4*C*bits(2*C*D)
for z in r['examples']:
    K=z['K'];T=bound(2,K,0)
    assert T==z['T'] and bound(43,K,0)==z['q43_odd_e_R'] and bound(43,K,T)==z['q43_binary_R']
print(json.dumps(dict(root_order_checks=counts,independent_packet_checks=checked,independent_bound_examples=len(r['examples']),all_passed=True),sort_keys=True,indent=2))
