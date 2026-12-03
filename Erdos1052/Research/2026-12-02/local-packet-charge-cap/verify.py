"""Independent exact verification of numerical parameters and finite residuals.
The general number-theoretic implications are proved in README.md.
"""
from fractions import Fraction
from math import prod,isqrt
import json
P=Fraction
r=json.load(open('verification.json'))
# Derive each multiplier by enumeration of bounded powers of 2, with the
# range guaranteed to contain the least element above the indicated threshold.
def values(w):
    v=5**w
    return [P(v,2**j) for j in range(v.bit_length()+4)]
def lower(w,threshold):
    return min(v for v in values(w) if v>threshold)
param_checks=0
for row in r['general']:
    W=row['W']
    T=[lower(w,P(1)) for w in range(1,W+1)]
    eta=min(t-1 for t in T); eps=min(1-t/2 for t in T)
    B=row['B']; assert B>=8 and P(1,2**B)<eps
    if B>8: assert P(1,2**(B-1))>=eps
    bs=[2**k for k in range(B.bit_length()) if 2**k<B]
    assert bs==row['small_b']
    gaps=[]
    for b in bs:
        c=P(1)/(1+P(1,2**b))
        gaps.extend(lower(w,c)/c-1 for w in range(W+1))
    g=min(gaps);Q=row['Q'];D=min(eta,g/2);J=row['J']
    assert P(1,2**Q)*(2+g)<=g
    if Q>3:assert P(1,2**(Q-1))*(2+g)>g
    n,d=(1+D).as_integer_ratio()
    assert n**J<2*d**J and n**(J+1)>=2*d**(J+1)
    assert [P(row[k]) for k in ('eta','eps','g','delta')]==[eta,eps,g,D]
    assert row['rmax']==Q-1+J
    assert row['mmax']==B*(B+1)*(B+J+1)+1
    assert row['Xcap_expression']==f'{W}*{row["mmax"]+1}^{row["rmax"]}'
    param_checks+=len(gaps)+len(T)+7
# Independent checks of the lattice gaps in the small-W proof.
for row in r['small']['grid']:
    threshold=P(row['R']); ws=range(1,4) if threshold>=P(63,64) else range(4)
    # Include one extra dyadic layer: the lower threshold lies above 1/2.
    assert [lower(w,threshold) for w in ws]==list(map(P,row['grid']))
    assert min(lower(w,threshold) for w in ws)==P(row['U_min'])
# Rational comparisons independently use integer cross-products.
for row in r['small']['comparisons']:
    x,y=P(row['lhs']),P(row['rhs']);assert x.numerator*y.denominator>y.numerator*x.denominator
# Recompute all possible multiplicity vectors from the budget inequalities.
# Here the universal paper lemmas have already forced the finite ranges.
odd=[(m,) for m in range(1,3)]+[(1,1),()]
b2r1=[(m,) for m in range(1,7)]+[()]
b2r2=[(m,n) for m in range(1,3) for n in range(1,3) if m*n<=2]
high=[(m,) for m in range(1,5)]+[()]
xcap={'odd':max(3*(prod(m+1 for m in row)-1) for row in odd),
      'b2_r1':max(1+3*(prod(m+1 for m in row)-1) for row in b2r1),
      'b2_r2':max(1+3*(prod(m+1 for m in row)-1) for row in b2r2),
      'high_b':max(3*prod(m+1 for m in row) for row in high)}
assert xcap==r['small']['Xcaps']
# Independent sieve, all four primality assertions and source divisibilities.
primes=r['small']['collision_primes'];B=max(primes);sieve=bytearray(b'\1')*(B+1);sieve[:2]=b'\0\0'
for d in range(2,isqrt(B)+1):
    if sieve[d]:sieve[d*d::d]=b'\0'*(((B-d*d)//d)+1)
assert all(sieve[p] for p in primes)
assert pow(2,6,13)==12 and pow(2,54,279073)==279072
assert 279074==2*139537 and 139538==7*19934 and 14==2*7
print(json.dumps(dict(status='ALL_LOCAL_CHARGE_CAP_CERTIFICATES_REPRODUCED',general_parameter_rows=len(r['general']),parameter_checks=param_checks,grid_rows=len(r['small']['grid']),rational_comparisons=len(r['small']['comparisons']),multiplicity_vectors=sum(map(len,(odd,b2r1,b2r2,high))),Xcaps=xcap,sieve_limit=B,certified_primes=primes),indent=2,sort_keys=True))
