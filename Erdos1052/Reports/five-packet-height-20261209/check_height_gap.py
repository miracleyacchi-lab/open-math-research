#!/usr/bin/env python3
"""Exact all-size height sieve arithmetic check; NOT a proof of original H2."""
from fractions import Fraction
import json

U=Fraction(1)
Uvals={}
for h in range(1,20):
    U *= Fraction(6*h+2,6*h+1)
    Uvals[h]=U

low=Fraction(23,24)
high=Fraction(48,23)
poss={}
for h in range(1,21):
    poss[h]=[(j,str(Fraction(2**h,5**(-j)) if j<0 else Fraction(2**h*5**j)))
             for j in range(-20,3)
             if low<(Fraction(2**h,5**(-j)) if j<0 else Fraction(2**h*5**j))<high]
assert {h:poss[h] for h in range(1,12)} == {
    1:[(0,'2')],2:[],3:[(-1,'8/5')],4:[],5:[(-2,'32/25')],6:[],
    7:[(-3,'128/125')],8:[(-3,'256/125')],9:[],10:[(-4,'1024/625')],11:[]}
assert Uvals[8]==Fraction(3604480,2416729)
assert Uvals[10]==Fraction(1048576,679357)
assert Uvals[8] < Fraction(256,125)*Fraction(23,24)
assert Uvals[10] < Fraction(1024,625)*Fraction(23,24)

cutoffs={}
for s,k_allow,k_deny in [(1,18,19),(2,28,29)]:
    b=2**s; H0=4 if s==1 else 6; W0=0 if s==1 else 1
    tests=[]
    for k in range(0,100):
        X=b-W0+3*k;Y=H0+7*k
        value=Fraction(5**X,2**Y)
        valid=Fraction(1)<value<Fraction(2)
        tests.append(valid)
        if k==k_allow: assert valid
        if k==k_deny: assert not valid
    assert all(tests[:k_allow+1]) and not any(tests[k_deny:])
    cutoffs[f's={s}']={'max_all_minimal_nonbase_count':k_allow,'max_tau_v':k_allow+1,
                      'first_rejected_count':k_deny}

# For minimal packet count k=1,2, the immediately higher X is forbidden by the 5-bit surplus gap.
for s,k,Xforbidden in [(1,1,6),(2,1,7),(1,2,9),(2,2,10)]:
    b=2**s;H0=4 if s==1 else 6
    y=0
    while 2**(y+1)<=5**Xforbidden:y+=1
    surplus=y-(H0+7*k)
    assert surplus in (1,2,3,4)

print(json.dumps(dict(status='PASS',scope='exact rational arithmetic controls; not Lean or proof by enumeration',
                      H_values_1_to_11={str(h):poss[h] for h in range(1,12)},
                      U8=str(Uvals[8]),U10=str(Uvals[10]),
                      H8_needed_abundance=str(Fraction(256,125)*Fraction(23,24)),
                      H10_needed_abundance=str(Fraction(1024,625)*Fraction(23,24)),
                      all_minimal_cutoffs=cutoffs),sort_keys=True,indent=2))
