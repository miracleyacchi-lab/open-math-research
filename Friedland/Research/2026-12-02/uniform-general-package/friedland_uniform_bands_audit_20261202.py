#!/usr/bin/env python3
"""Exact integer arithmetic audit of universal Friedland rank bands.
No sample can prove all positive integers; symbolic arguments are in the note.
No randomized tests, floating point, or library dependencies.
"""
import json
from math import gcd

def ceildiv(n,d):
    assert n>=0 and d>0
    return (n+d-1)//d

def rank0(a,b,c):
    return ceildiv(a*b*c,a+b+c-2)

n_pairs=0; n_endpoints=0; n_plateau_widths=0
for a in range(3,151):
    for b in range(a,151):
        B=(a-1)*(b-1)
        s=a+b-2
        L=ceildiv(B,s+1)
        low=max(b,B-L+1)
        n_pairs+=1
        assert rank0(a,b,B)==B+1
        for c in range(low,B+1):
            assert rank0(a,b,c)==B+1,(a,b,c)
            delta=B-c
            assert rank0(a,b,c)==B+1-((delta+1)*s)//(s+c)
            # Individual-variable grid bounds fit the exact formal Fin D.
            assert max(b+c-1,a+c-1,a+b-1)<=2*a*b*c
            n_plateau_widths+=1
        if low>b:
            assert rank0(a,b,low-1)<=B,(a,b,low-1)
            n_endpoints+=1

k2_counts=0; gap_counts=0
for a in range(4,10001):
    for b in (a,a+1):
        B=(a-1)*(b-1);s=a+b-2;r=B-1
        upper=r*s//(s+2)
        prior=r-ceildiv(r,a)
        assert upper==prior,(a,b,upper,prior)
        assert rank0(a,b,upper)==r
        lower=(r-1)*s//(s+3)+1
        assert rank0(a,b,lower)==r
        if lower> b:assert rank0(a,b,lower-1)<=r-1
        k2_counts+=1
    b=a+2;B=(a-1)*(b-1);s=a+b-2;r=B-1
    current_max=r-ceildiv(r,a)
    target_max=r*s//(s+2)
    assert target_max==current_max+1==a*a-a-1
    assert r*(s+target_max)-a*b*target_max==2
    assert rank0(a,b,target_max)==r
    gap_counts+=1

obstacles=[]
for n in range(4,10001):
    old=rank0(n,n,n)
    new=rank0(n,n,n+1)
    k=new-old
    missing=n*n-(old+k*(2*n-1))
    assert missing>0,(n,old,new,k,missing)
    if n<=12:obstacles.append({'n':n,'old':old,'new':new,'new_terms':k,'deficit':missing})

report={
 'kind':'exact_integer_regression_not_a_proof_of_infinite_claim',
 'pairs_a_b_3_to_150':n_pairs,
 'near_boundary_verified_widths':n_plateau_widths,
 'checked_last_plateau_lower_transition':n_endpoints,
 'third_band_a_eq_b_or_b_eq_a_plus_1_a_4_to_10000':k2_counts,
 'gap_one_b_eq_a_plus_2_a_4_to_10000':gap_counts,
 'zero_pad_obstruction_n_4_to_10000_count':9997,
 'zero_pad_examples':obstacles,
 'explicit_q2_family':'(n,n+2,n^2-n-1) has rank ceiling n^2-2 and slack 2 for all n>=4',
 'independent_GF3_4x6x11':'264x294, rank 264, right inverse all 69696 entries verified separately'
}
print(json.dumps(report,indent=2,ensure_ascii=False))
from pathlib import Path
Path('/mnt/data/friedland_uniform_bands_results_20261202.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
