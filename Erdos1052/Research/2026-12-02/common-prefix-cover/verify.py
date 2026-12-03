#!/usr/bin/env python3
"""Independent exact arithmetic checker for cutoff and gap certificates."""
from fractions import Fraction as F
from itertools import combinations
from math import prod
from pathlib import Path
import json

r=json.loads(Path(__file__).with_name('verification.json').read_text())
for row in r['cutoffs']:
    K,m=row['K'],row['m'];N=K+1
    # Calculate the bound by its recurrence, not an exponent formula.
    D=1
    for _ in range(N):D=5*N*D*D
    assert D.bit_length()==row['D_bits']
    # 2*(m+1)^2+8*(m+1)+12 = 2*m^2+12*m+22.
    assert (8*m*m+48*m+88)*D<1<<m
    assert (8*(m-1)**2+48*(m-1)+88)*D>=1<<(m-1)
# Alternative check of geometric tail by h-first instead of t-first partition.
for m in range(2,161):
    B=1<<m
    g=F(0)
    for h in range(1,m+1):
        t=0;z=1<<h
        while z<=B:z*=5;t+=1
        g+=F(5,z)
    g+=F(5,B) # h>m, all t>=0: 4*2^-m*(5/4)
    assert g<F(8*(m+1)+10,B)
count=0
for k in range(1,7):
    D=1
    for _ in range(k):D=5*k*D*D
    for A in combinations(range(3,36,2),k):
        den=prod(A);num=prod(x+1 for x in A)
        if num>=2*den:continue
        assert 2*D*(2*den-num)>=den
        count+=1
for row in r['known_outside_H2']:
    n=int(row['n']);q=n;d=2;parts=[]
    while d*d<=q:
        z=1
        while q%d==0:q//=d;z*=d
        if z>1:parts.append(z)
        d+=1
    if q>1:parts.append(q)
    assert prod(parts)==n and prod(x+1 for x in parts)==2*n
print(json.dumps({'status':'INDEPENDENT_COMMON_PREFIX_CHECKS_OK','cutoff_rows':len(r['cutoffs']),'tail_rows':159,'distinct_small_product_cases_below_2':count,'known_number_controls':len(r['known_outside_H2'])},indent=2))
