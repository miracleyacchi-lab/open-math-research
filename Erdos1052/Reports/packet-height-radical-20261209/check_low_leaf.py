#!/usr/bin/env python3
"""Exact rational checks of the H=7 forced 19/7 leaf theorem; not an H2 solver."""
from fractions import Fraction as F
from math import isqrt
import json

def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))

def f_d(b,d):
    def fact(n):
        f={};p=2
        while p*p<=n:
            while n%p==0:f[p]=f.get(p,0)+1;n//=p
            p=3 if p==2 else p+2
        if n>1:f[n]=f.get(n,0)+1
        return f
    def mobius(n):
        v=fact(n)
        return 0 if any(i>1 for i in v.values()) else (-1)**len(v)
    v=F(1)
    for t in range(1,d+1):
        if d%t:continue
        mu=mobius(d//t)
        term=F(5**(b*t)+1,5**(b*t))
        if mu==1:v*=term
        elif mu==-1:v/=term
    return v

T2=F(128,125)*(1-F(1,15000))
T4=F(128,125)*(1-F(1,624))
UB=F(6336,6223)
assert UB<T4<T2
assert F(26,25)*(1-F(1,15000))>F(128,125)
assert (F(25,26)/(1-F(1,15000)))<F(15000,14999)
assert F(624,623)>1

progressions=[(1,4,2),(3,2,2),(5,4,2),(2,3,2),(4,3,2),(6,3,2)]
grid=sum((F(1,2**h*5**w0)/(1-F(1,25)) for h,w0,_ in progressions),F(0))
assert grid==F(113,12800)
assert F(200,99)*grid==F(113,6336)
assert 1/(1-F(200,99)*grid)==UB
for n,factors in [(49,(7,7)),(319,(11,29)),(799,(17,47)),(625,(5,5,5,5))]:
    product=1
    for q in factors:product*=q
    assert product==n and not prime(n)
assert prime(19) and prime(79) and prime(199) and prime(1249)

A1=F(80,79)*F(158,157)*F(1250,1249)**2
A2=F(80,79)*F(158,157)*F(314,313)*F(1250,1249)
A3=[F(80,79)*F(3950,3949)*F(7898,7897)*F(15794,15793),
    F(80,79)*F(158,157)*F(7850,7849)*F(15698,15697),
    F(80,79)*F(158,157)*F(314,313)*F(15650,15649)]
assert all(z<T2 for z in [A1,A2]+A3)

# Nonbase packet samples for b2: squarefree mu(d)=+1 cannot have H7.
profiles=[]
for d in (15,21,35,77,105,9,25,27,49,3,5,7,11):
    f=f_d(2,d)
    # Leading mu on t=1 detects squarefree even omega if f>26/25*(14999/15000).
    fsquare=d in (15,21,35,77)
    if fsquare:assert f>F(128,125)
    else:assert f<=F(15000,14999)
    profiles.append((d,str(f)[:45]))

assert 13+1==2*7 and 7+1==8
assert 313+1==2*157 and 157+1==2*79 and 79+1==16*5
assert F(25,16)*(F(125,128)**1)>1
assert F(125,64)*(F(125,128)**2)>1
assert 5**5 >2**11 and 5**5<2**12
assert 5**6 >2**13 and 5**6<2**14
assert 5**9 >2**20 and 5**9<2**21
assert 5**2<=3*9<5**3
assert 11*5**9==21484375

result=dict(status='PASS',scope='finite exact rational checks; the all-size proof is in LOW_LEAF_FORCING.md',
    universal_no_low_leaf_upper=str(UB),H7_packet_lower_b2=str(T2),H7_packet_lower_b4=str(T4),
    grid_sum=str(grid),leaf79_upper_cases={
      'ancestor_1':str(A1),'ancestor_2':str(A2),
      'ancestor_3':list(map(str,A3))},
    small_composite_certificates=[49,319,799,625],
    normalized_packet_profiles=profiles,
    global_minimum_exception_caps={'e2v_at_most_one_H7':1,'e4v_at_most_two_H7':2},
    all_minimal_e_caps={'e2q':18750,'e4q':109375,'e4q_square':21484375})
print(json.dumps(result,indent=2,sort_keys=True))
