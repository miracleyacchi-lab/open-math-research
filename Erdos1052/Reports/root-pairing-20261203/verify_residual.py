#!/usr/bin/env python3
"""Independent enumeration over prime q rather than over J, for both b."""
import json
from math import isqrt

def prime_by_trial(n):
    if n<2:return False
    if n%2==0:return n==2
    if n%3==0:return n==3
    for d in range(5,isqrt(n)+1,6):
        if n%d==0 or n%(d+2)==0:return False
    return True

out={};ref=json.load(open('prime_residual.json'))
for b in (2,4):
    c=5**b;Q0=c+1;cap=2*c*Q0;qmin=max(11,(41+b-1)//b)
    pr=bytearray(b'\1')*cap;pr[0:2]=b'\0\0'
    for p in range(2,isqrt(cap-1)+1):
        if pr[p]:pr[p*p:cap:p]=b'\0'*((cap-1-p*p)//p+1)
    rows=[];steps=0;tests=0;next_rows=[];first_candidates=0
    for q in range(qmin,cap):
        if not pr[q]:continue
        steps+=1
        # cJ=1+bql, 1<=l<c: exactly one class of l mod c.
        l=(-pow(b*q,-1,c))%c
        assert 1<=l<c and (1+b*q*l)%c==0
        J=(1+b*q*l)//c
        if J>b*q or J%2!=1 or J%3!=1 or J%b!=1 or J%5!=3:continue
        first_candidates+=1
        p=1+2*b*q*l
        if pow(5,b*q,p)!=p-1 or pow(5,2*b,p)==1:continue
        if not prime_by_trial(p):continue
        A=Q0*p+1; Z=0; rem=A
        while rem%5==0:Z+=1;rem//=5
        U=b*q//J
        rows.append([J,p,q,l,Z,U])
        # No prime or descendant condition is imposed on the next child product.
        for z in range(b+1,Z+1):
            for J1 in range(1,U+1):
                tests+=1
                if (5**z*J1-1)%(b*q):continue
                next_rows.append([J,p,q,z,J1])
    assert sorted(rows)==sorted(ref[str(b)]['first_rows'])
    assert not next_rows
    out[str(b)]=dict(prime_q_cases=steps,first_congruence_candidates=first_candidates,first_rows=sorted(rows),second_brute_force_tests=tests,second_rows=next_rows,identical=True)
# Separate reverse enumeration for the small-child auxiliary certificate.
from math import gcd
small_rows={}
for b in (2,4):
    rows=[];candidates=0
    for p in range(2*b+1,2*5**b*25,2*b):
        if p%3!=1 or not prime_by_trial(p):continue
        J=(p+1)//2;w=0
        while J%5==0:J//=5;w+=1
        if not(1<J<=25 and w<=b and gcd(J,30)==1):continue
        if any(J%(d*d)==0 for d in range(2,isqrt(J)+1)):continue
        candidates+=1
        x=5%p;o=1
        while x!=1:x=x*5%p;o+=1
        if o%(2*b)==0 and o//(2*b)>=11 and prime_by_trial(o//(2*b)):
            rows.append([J,w,p,o])
    assert not rows
    small_rows[str(b)]=dict(reverse_prime_candidates=candidates,survivors=rows)
out['small_child_reverse']=small_rows
print(json.dumps(out,sort_keys=True,indent=2))
