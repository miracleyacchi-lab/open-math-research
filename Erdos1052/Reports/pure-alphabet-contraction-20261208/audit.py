"""Exact integer certificate: pure unary word summability at s=7/25.
Requires numpy/scipy (int64 with explicit overflow guard). No float computations.
"""
import hashlib, json
from fractions import Fraction
from math import prod
import numpy as np
from scipy.sparse import coo_matrix

PRIMES=(5,7,11,13,17)
Q=prod(PRIMES)
T=Fraction(824,1000)
B=10**8
U=1000
assert T**25*2**7>1  # T > 2^(-7/25)
period=next(i for i in range(1,1000) if pow(2,i,Q)==1)
assert period==120
rs=np.arange(Q,dtype=np.int64)
rs=rs[np.logical_and.reduce([(rs%p!=0)&(rs%p!=p-1) for p in PRIMES])]
idx=np.full(Q,-1,dtype=np.int64); idx[rs]=np.arange(len(rs))
rows=[]; cols=[]; weights=[]
for h in range(1,period+1,2):
    value=B*T**h/(1-T**period)
    weight=-(-value.numerator//value.denominator)
    j=idx[(pow(2,h,Q)*rs-1)%Q]; ok=j>=0
    rows.append(np.flatnonzero(ok)); cols.append(j[ok]); weights.append(np.full(sum(ok),weight,dtype=np.int64))
row=np.concatenate(rows); col=np.concatenate(cols); wt=np.concatenate(weights)
M=coo_matrix((wt,(row,col)),shape=(len(rs),len(rs)),dtype=np.int64).tocsr()
rowmax=int(M.sum(axis=1).max()); assert rowmax<3*B
v=np.full(len(rs),U,dtype=np.int64)
for step in range(1,1001):
    assert rowmax*int(max(v))*1000 < 2**63-1
    mv=M@v
    if np.all(1000*mv<=999*B*v):
        break
    v=U+(mv+B-1)//B
else: raise AssertionError('no certificate')
# independently verify every row by direct modular calculation, Python big ints
weights_per_h={h:-(-(B*T**h/(1-T**period)).numerator//(B*T**h/(1-T**period)).denominator) for h in range(1,period+1,2)}
lookup={int(r):int(x) for r,x in zip(rs,v)}
worst=Fraction(0)
checks=0
for r,x in lookup.items():
    value=sum(w*lookup.get((pow(2,h,Q)*r-1)%Q,0) for h,w in weights_per_h.items())
    assert value==int(mv[int(idx[r])])
    assert 1000*value<=999*B*x
    worst=max(worst,Fraction(value,B*x));checks+=1
vmin=int(min(v));vmax=int(max(v));word_bound=-(-(1000*vmax)//vmin)
# round up uniform bounds for all finite paths, including length zero
assert word_bound>=Fraction(1000*vmax,vmin)
out={'Q':Q,'primes':PRIMES,'period':period,'states':len(rs),'edge_occurrences':len(row),'scale':B,'t':'103/125','iterations':step,'v_min':vmin,'v_max':vmax,'rowmax':rowmax,'rho':'999/1000','worst_ratio':str(worst),'word_sum_bound':word_bound,'independent_row_checks':checks,'vector_sha256':hashlib.sha256(v.astype('<i8').tobytes()).hexdigest()}
print(json.dumps(out,sort_keys=True,indent=2))
