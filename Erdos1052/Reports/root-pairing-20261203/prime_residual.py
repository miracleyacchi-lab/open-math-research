#!/usr/bin/env python3
"""Complete residual v=q search under e>=M5 for even e, H2.
The proof supplies q<2(5^b+1)5^b. No previous M5 lower bound is used.
No primality assumptions about surviving second roots needed.
"""
from math import isqrt
import json

def sieve(n):
    a=bytearray(b'\1')*(n+1);a[0:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if a[p]: a[p*p:n+1:p]=b'\0'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if a[p]]

# Max first root p<2*625*4*782500=3,912,500,000.
small=sieve(63000)
def factor(n):
    f={}
    for p in small:
        if p*p>n:break
        while n%p==0:f[p]=f.get(p,0)+1;n//=p
    if n>1:
        assert n<63000**2
        f[n]=f.get(n,0)+1
    return f

def prime(n):
    return n>1 and factor(n)=={n:1}

def order5(p):
    o=p-1
    for q in factor(o):
        while o%q==0 and pow(5,o//q,p)==1:o//=q
    return o

def vp5(n):
    assert n
    t=0
    while n%5==0:n//=5;t+=1
    return t

out={}
for b in (2,4):
    c=5**b; Q0=c+1; cap=2*Q0*c
    # Only e>=41 and gcd(v,105)=1 are used.
    qmin=max(11,(41+b-1)//b)
    if qmin>=cap:
        out[str(b)]={'q_exclusive_upper':cap,'q_min':qmin,'empty':True};continue
    Jmax=b*(cap-1); count={'congruence_J':0,'first_fermat':0,'first_prime':0,'root_order':0,'q_admissible':0,'second_z':0,'second_congruence':0,'second_order_test':0}
    rows=[];second=[]
    for J in range(1,Jmax+1,2):
        if J%3!=1 or J%b!=1 or J%5!=3:continue
        count['congruence_J']+=1
        p=2*c*J-1
        if pow(5,p-1,p)!=1:continue
        count['first_fermat']+=1
        if not prime(p):continue
        count['first_prime']+=1
        o=order5(p)
        if o%(2*b):continue
        q=o//(2*b)
        if not(qmin<=q<cap and J<=b*q):continue
        count['root_order']+=1
        if not prime(q):continue
        count['q_admissible']+=1
        l=(c*J-1)//(b*q)
        assert 1<=l<c and c*J-1==b*q*l
        A=Q0*p+1; Z=vp5(A); Jnextmax=b*q//J
        rows.append([J,p,q,l,Z,Jnextmax])
        # No restriction on deeper descendants or squarefree J. Allow all positive J'.
        for z in range(b+1,Z+1):
            count['second_z']+=1
            r=pow(pow(5,z,b*q),-1,b*q)
            for J1 in range(r,Jnextmax+1,b*q):
                count['second_congruence']+=1
                p1=2*5**z*J1-1
                if p1<=1 or p1==p:continue
                # Only necessary order condition, never probable-prime acceptance.
                if pow(5,b*q,p1)!=p1-1:continue
                count['second_order_test']+=1
                second.append([J,p,q,z,J1,p1])
    out[str(b)]={'q_exclusive_upper':cap,'q_min':qmin,'Jmax':Jmax,'counts':count,'first_rows':rows,'unexcluded_second_rows':second}
assert all(not r.get('unexcluded_second_rows') for r in out.values())
print(json.dumps(out,sort_keys=True,indent=2))
