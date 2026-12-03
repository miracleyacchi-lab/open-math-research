#!/usr/bin/env python3
"""Exact arithmetic controls for the leaf-order bound. Not a proof of Matveev."""
from fractions import Fraction as F
from math import prod, isqrt
import json

def prime(n):
    if n<2:return False
    if n%2==0:return n==2
    return all(n%d for d in range(3,isqrt(n)+1,2))

def factors(n):
    d=2; out=[]
    while d*d<=n:
        while n%d==0:out.append(d);n//=d
        d=3 if d==2 else d+2
    if n>1:out.append(n)
    return out

def val(n,q):
    assert n>0
    s=0
    while n%q==0:n//=q;s+=1
    return s

def order(beta,q,m):
    modulus=q**m; t=(q-1)*q**(m-1)
    for p in set(factors(q-1)+[q]):
        while t%p==0 and pow(beta,t//p,modulus)==1:t//=p
    assert pow(beta,t,modulus)==1
    return t

def root_count_cap(K):
    r=0;P=1
    while P*(6*(r+1)+1)<=K:r+=1;P*=6*r+1
    return r

def threshold(K,d):
    return (3+K.bit_length())*(2**44*(1+d.bit_length()))**(root_count_cap(K)+1)

def cap(q,K):
    u=max(val(2**(q-1)-1,q),val(5**(q-1)-1,q))
    c=root_count_cap(K)+1; L=3+K.bit_length(); g=q.bit_length()-1
    B=L*(2**44*(1+q.bit_length())*(u+1))**c
    S=max(16,(4*c*c+g*g-1)//(g*g),(2*B.bit_length()+g-1)//g)
    return u,S,u+S,B,c,g

# Matveev's 3-log rational-field constant, with A1=1,A2=2.
assert 14*30**6*3**5*2//10 < 10**12
# Check simple integer majorants used in the height recurrence.
for l in range(1,4097):
    assert 2*10**12*(l+3)+2*(l+3)+1 < 2**43*(1+l)
    assert 1+2**43*(1+l)<=2**44*(1+l)

lifting=0;endpoint=0;cardinality=0; records=[]
Ks=(1,7,100,50000,10**6,10**12,10**50,10**200)
for K in Ks:
    r=root_count_cap(K);P=prod(6*i+1 for i in range(1,r+1))
    assert P<=K<P*(6*(r+1)+1);cardinality+=1
for q in range(7,2001):
    if not prime(q):continue
    for beta in (2,5):
        t=order(beta,q,1);u=val(beta**(q-1)-1,q)
        assert u==val(beta**t-1,q)
        for m in range(1,7):
            assert order(beta,q,m)==t*q**max(0,m-u);lifting+=1
    for K in Ks:
        u,S,M,B,c,g=cap(q,K)
        # The contradiction at the stated endpoint, using exact integers.
        assert S>=16 and g*g*S>=4*c*c and g*S>=2*B.bit_length()
        assert q**S>B*S**c
        assert q**S>threshold(K,q**M)
        endpoint+=1
        if q in (11,43,1093) and K in (1,50000,10**12):
            records.append(dict(q=q,K=K,root_cap=c-1,lifting=u,exponent_strict_upper=M,
                                two_place_old=4*(10**13*q*(2+K.bit_length()))*(2*(10**13*q*(2+K.bit_length()))*(10**14*(2+K.bit_length())*(1+q.bit_length()))).bit_length()))

# Complete factorizations of small genuine cyclotomic packets. The largest
# prime is checked by deterministic trial division, not a probable-prime test.
# These are source packets, NOT examples satisfying the full exact balance.
packet_data=[(7,1,[29,449]),(11,1,[23,67,5281]),(13,1,[5227,38923]),
             (17,1,[3061,41540861]),(19,1,[761,19609,213029]),
             (7,2,[49105547,1866013003,2481357870461])]
packets=[];prefix_checks=0;root_checks=0
for q,m,ps in packet_data:
    d=q**m;Q=(5**d+1)//(5**(d//q)+1)
    assert prod(ps)==Q and len(set(ps))==len(ps)
    assert all(prime(p) and p>=2*d+1 for p in ps)
    H=W=0; J=1;fr=F(1);leaves=[];rows=[]
    for p in sorted(ps):
        assert pow(5,d,p)==p-1 and all(pow(5,2*d//l,p)!=1 for l in (2,q))
        h=val(p+1,2);w=val(p+1,5);j=(p+1)//(2**h*5**w)
        assert j%2 and j%5 and (p-1)%(2*d)==0
        if w:assert h==1
        if j==1:
            beta,z=(5,w) if w else (2,h-1)
            assert z>=1 and z%order(beta,q,m)==0
            leaves.append([p,beta,z])
        H+=h;W+=w;J*=j;fr*=F(p+1,p);root_checks+=1
        rows.append([p,h,w,j])
    assert fr<2 and H<4*d and W<4*d and len(ps)<d
    # First layer use 6; later layers normalize by 5^(d-d/q).
    gamma=6 if m==1 else 1;D0=d if m==1 else d-d//q;D=d if m==1 else d//q
    rho=F(gamma*Q,5**D0); V=F(gamma*2**H*5**W*J,5**D0)
    assert V==rho*fr and abs(rho-1)<=F(1,5**D)
    f=F(1);S=3+J.bit_length();s=len(ps)
    for i in range(s+1):
        lam=abs(V/f-1);assert lam>0
        if i<s:
            p=sorted(ps)[i]
            assert lam<=3*(F(s-i,p+1)+F(1,5**D))
            assert min(D,p.bit_length())<2**43*(1+d.bit_length())*S
            f*=F(p+1,p);S+=p.bit_length()
        else:assert lam==abs(rho-1) and D<2**43*(1+d.bit_length())*S
        prefix_checks+=1
    packets.append(dict(q=q,m=m,d=d,roots=rows,J=J,H=H,W=W,leaves=leaves,prefixes=s+1))

# Exact counting-product identity for modest orders; no extrapolation to
# a proof of finiteness. Every small-order prime divides this product.
order_product=0
for n in (1,2,3,5,8,16,32,64):
    G=prod((2**i-1)*(5**i-1) for i in range(1,n+1))
    assert G.bit_length()<=2*n*(n+1)
    for q in range(7,501):
        if prime(q) and min(order(2,q,1),order(5,q,1))<=n:
            assert G%q==0;order_product+=1

out=dict(lifting_controls=lifting,explicit_m_endpoint_controls=endpoint,root_count_controls=cardinality,
         recurrence_constant_controls=4096,root_controls=root_checks,prefix_controls=prefix_checks,
         order_product_controls=order_product,packets=packets,examples=records)
print(json.dumps(out,sort_keys=True,indent=2))
