#!/usr/bin/env python3
"""Independent exact reconstruction of all grid/leaf/layer rows (no audit.py import)."""
from fractions import Fraction
from itertools import accumulate
from collections import Counter
from math import isqrt,prod,gcd
import json,sys
sys.set_int_max_str_digits(0)
R=json.load(open(sys.argv[1])); W=R['max_w']; K=R['max_k']
# Sieve all trial divisors through the square root of the greatest candidate.
limit=isqrt(2**max(R['max_cutoff'].values()))
sieve=bytearray(b'\x01')*(limit+1);sieve[:2]=b'\0\0'
for d in range(2,isqrt(limit)+1):
    if sieve[d]:sieve[d*d::d]=b'\0'*(((limit-d*d)//d)+1)
pr=[i for i in range(2,limit+1) if sieve[i]]
def isp(n):
    return n>=2 and all(n%d for d in pr if d*d<=n)
def power_ceiling(n,b):
    lo=0;hi=n.bit_length()+1
    while lo<hi:
        mid=(lo+hi)//2
        if b**mid>=n:hi=mid
        else:lo=mid+1
    return lo

def irows(p,b,key):
    running=Fraction(1);records=[]; rows=[]; cache={}
    for j in range(1,W+1):
        n=p**j; k=power_ceiling(n,b)-1
        assert b**k<n<b**(k+1)
        # Closest ratios on each side of 1.
        d=b**k;up=Fraction(n-d,d);down=Fraction(b*d-n,b*d)
        v=min(up,down)
        if v<running:
            running=v; records.append({'w':j,'gap':str(v)})
        m=0
        while 2*(4*(m+1)**2+8)*running.denominator>=2**m*running.numerator:m+=1
        if m not in cache:
            assert 2**m<=2**max(R['max_cutoff'].values())
            L=[]
            for h in range(1,m+1):
                for t in range(0,(m-h)//2+1):
                    q=2**h*5**t-1
                    if q<=2**m and q not in (2,5) and isp(q):L.append((h,t,q))
            cache[m]=L
        L=cache[m]
        mx=(4*running.denominator+running.numerator-1)//running.numerator
        # Strict count inequalities n*lambda<2 (or <1 for odd-e binary).
        bound2=(2*running.denominator-1)//running.numerator
        bound1=(running.denominator-1)//running.numerator
        if p==5:
            gen=min(sum(t<=j for h,t,l in L),bound2)
            odd=min(sum(t<=j and l!=3 for h,t,l in L),bound1)
        else:
            gen=min(sum(h<=j for h,t,l in L),bound2);odd=None
        rows.append(dict(w=j,m=m,minx=mx,general=gen,odd=odd))
    assert records==R[key+'_records']
    assert rows==R[key+'_grid']
    return rows
B=irows(5,2,'binary');F=irows(2,5,'five')
OP=[p for p in pr if p!=2][:K]
assert len(OP)==K

def independent_best(k,src,base,Z,rows):
    values=[]
    for r in range(1,k):
        g=prod(OP[k-r:k]);N=2**(k-r)
        lower=0
        col='odd' if src=='odd_binary' else 'general'
        Cmin=2**r if src=='five' else 1
        # Count contribution of every layer, including layers below the baseline.
        for w in range(max(Cmin,W+1)):
            if w<Cmin:lower+=max(N-Z,0)
            elif w<=W:
                row=rows[w-1]
                if power_ceiling(row['minx'],base)<=g:lower+=max(N-Z-row[col],0)
        values.append(dict(k=k,r=r,g_min=g,groups=N,zero_allowance=Z,lower=lower))
    return sorted(values,key=lambda x:(-x['lower'],x['r']))[0]
for row in R['tables']:
    k=row['k']
    for src,base,Z,grid in [('odd_binary',4,0,B),('all_binary',2,6,B),('five',5,0,F)]:
        assert independent_best(k,src,base,Z,grid)==row[src],(k,src)
# Independent eligible packet counts: precompute only the small threshold-crossing power.
for row in R['prime_powers']:
    q,m,src=row['q'],row['m'],row['source'];binary=src=='odd_binary';grid=B if binary else F;base=4 if binary else 5
    idx=[j for j in range(1,m) if q%3==1 or j%2==0] if binary else list(range(m))
    lower=len(idx)
    for v in grid:
        g=power_ceiling(v['minx'],base)
        first=power_ceiling(g,q)
        n=sum(j>=first for j in idx) # exact direct count
        lower+=max(n-v['odd' if binary else 'general'],0)
    assert row['eligible']==len(idx) and row['lower']==lower
print(json.dumps({'status':'INDEPENDENT_LEAF_PACKING_ACCEPTED','grid_rows':len(B)+len(F),'best_group_tables':3*len(R['tables']),'prime_power_tables':len(R['prime_powers']),'trial_divisor_sieve_limit':limit,'max_cutoff':R['max_cutoff']},sort_keys=True))
