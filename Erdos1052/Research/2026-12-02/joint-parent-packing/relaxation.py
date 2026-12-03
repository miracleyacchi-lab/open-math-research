"""An explicit limitation witness with a disjoint high-leaf allocation.
Does not construct an infinite forest or a unitary perfect number.
"""
from fractions import Fraction as F
from pathlib import Path
from math import prod,isqrt,log2
import json
D=Path(__file__).parent
j=json.loads((D/'interval.json').read_text())
S=F(json.loads((D/'verification.json').read_text())['S_C']);C=j['C'];W=F(C+2,C);ell=524287
assert ell>C and all(ell%d for d in range(2,isqrt(ell)+1))
assert ell+1==2**19
s2=S-F(2,ell+1);assert 0<s2<S
f5=F(320,313);l5=f5*F(ell+1,ell);u5=f5*F(ell+1,ell-1)
for r in j['rows']:
    if not r['beta1_survives']:continue
    # Use the validated compatible prefix for beta factor 1, not the beta-cap-only witness.
    f=F(r['beta1_witness_F']);roots=r['beta1_witness_roots'];f2=f/f5;U2=f2*W**len(roots)/(1-s2)
    lo=max(f2,F(2)/u5);hi=min(U2,F(2)/l5)
    if lo<hi:break
else:raise AssertionError('no strict interval witness')
# Reconstruct the entire prefix from its actual root labels using trial division.
from math import isqrt
def ch(p):
    n=p+1;cs=[];d=2
    while d*d<=n:
        while n%d==0:cs.append(d);n//=d
        d=3 if d==2 else d+2
    if n>1:cs.append(n)
    return [q for q in cs if q not in (2,5)]
V=set();todo=list(roots)+[3,313];supplied=[]
while todo:
    p=todo.pop()
    if p in V:continue
    assert p<=C and all(p%d for d in range(2,isqrt(p)+1))
    V.add(p);cs=ch(p);supplied+=cs;todo+=cs
assert len(supplied)==len(set(supplied)) and V-set(supplied)==set(roots)|{3,313}
assert prod((F(p+1,p) for p in V),start=F(1))==f
assert {313,157,79}<=V
D2=V-{313,157,79};t2=0
for p in D2:
    n=p+1
    while n%5==0:n//=5;t2+=1
h5=6+19
# Locate one interior value using approximate screening, then certify by exact integer arithmetic.
# Existence of infinitely many values follows independently from irrational rotation.
from math import log2
middle_lo=(2*lo+hi)/3;middle_hi=(lo+2*hi)/3
L=log2(float(middle_lo));H=log2(float(middle_hi));alpha=log2(5)
for X in range(max(t2,20),10**7):
    x=X*alpha;frac=x-int(x)
    if L<frac<H:
        M=5**X;Y=M.bit_length()-1
        if middle_lo.numerator*2**Y<M*middle_lo.denominator and M*middle_hi.denominator<middle_hi.numerator*2**Y:break
else:raise AssertionError('no explicit interior X under diagnostic search resource')
assert Y>=h5
# For a very large literal exponent, only modular tests / rational error bounds are needed.
a=2**33
# Choose prime q>C and q>X so e=4q>=X. This does not create a full solution.
q=max(C,X)+1
if q%2==0:q+=1
while any(q%d==0 for d in range(3,isqrt(q)+1,2)):q+=2
e=4*q
assert a>=Y and e>=X
for p in V:
    assert pow(2,a,p)!=p-1
    assert (pow(5,e,p)==p-1)==(p==313)
# Exact inequalities for corrected source ratios. Avoid allocating 2^a or 5^e.
# 2^-a <= 2^-95 and 5^-e <= 5^-41 are sufficient for this interior witness.
T=F(M,2**Y)
assert T/(1+F(1,2**95))>f2
assert T<U2
assert 2/(T*(1+F(1,5**41)))>l5
assert 2/T<u5
result=dict(status='STRICT_DISJOINT_TAIL_RELAXATION_WITNESS',support=sorted(V),binary_prefix=sorted(D2),five_prefix=[79,157,313],reserved_five_leaf=ell,high_root_labels=list(roots),S_binary=str(s2),F2_lower=str(f2),F2_upper=str(U2),F5_lower=str(l5),F5_upper=str(u5),T_lower=str(lo),T_upper=str(hi),X=X,Y=Y,a=a,e=e,prime_odd_part_e=q,prefix_binary_5_weight=t2,minimum_five_2_weight=h5,limitations='Compatible complete prefix only; high-parent completion, exact large source factorizations, and actual tail realization omitted. Not a solution or nonfiniteness proof.')
(D/'relaxation.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
print(result['status'],'vertices',len(V),'X',X,'Y',Y,'T interval',float(lo),float(hi),'reserved leaf',ell)
