"""Independent exact checker. Does not import the generator.
Uses log(5)=2 log(2)+log(5/4), and checks each rational witness directly.
"""
from fractions import Fraction as F
from math import gcd
import json
from pathlib import Path

# atanh series at 1/3 and 1/9. Independent from log(5) at 2/3.
def atanh_box(z, n=200):
    s=sum((F(2,2*k+1)*z**(2*k+1) for k in range(n)),F(0))
    # deliberately weaker geometric tail
    return s,s+2*z**(2*n+1)/(1-z*z)

l2,u2=atanh_box(F(1,3))
l54,u54=atanh_box(F(1,9))
lo,hi=2+l54/u2,2+u54/l2
assert 2<lo<hi<3
assert F(1,2)<l2<u2<1 and 1<2*l2+l54<2*u2+u54<2
# 1.4*30^5*2^(4.5)*2 < (336/5)*30^5 < 2^31
assert 336*30**5<5*2**31
# Known X>=21 gives a>=Y>=48; check the floor exactly.
assert 2**48 < 5**21 < 2**49
r=json.loads(Path('verification.json').read_text())
assert r['status']=='EXACT_NESTED_GAP_CERTIFICATES'
steps=0
excluded=[]
seen=set()
for case in r['cases']:
    R,base,minimum=case['R'],case['base'],case['minimum']
    assert R>=1 and (base,minimum) in [(2,48),(5,41)]
    assert (R,base) not in seen
    seen.add((R,base))
    k=(3*R-1).bit_length()
    U=2**40*(k+1)
    # m >= U violates m < 2^32*(1+log2(3*R*m));
    # at U use this integer upper bound for the logarithm;
    # m/U >= 1, log2(m/U) <= 2*(m/U-1), U/2^32 > 2.
    assert U>2**32*(1+(3*R*U-1).bit_length())
    assert U>2**33
    for step in case['steps']:
        assert step['U']==U and U>=minimum
        N=R*U; assert step['N']==N
        p,q=step['p'],step['q']
        assert q>N and gcd(p,q)==1
        E=max(abs(q*lo-p),abs(q*hi-p))
        assert N*E<1
        # |x alpha-y| >= (1-N*E)/q for every integer y, 1<=x<=N.
        g=(1-N*E)/q*l2
        if base==2: g/=1+F(1,2**minimum)
        V=step['new_U']
        assert 0<=V<=U
        if V<U: assert g*base**(V+1)>=1
        U=V
        steps+=1
    assert case['cap']==U
    assert case['excluded']==(U<minimum)
    if case['excluded']: excluded.append([R,base,U])
assert [10**12,2,47] in excluded
assert [10**26,5,40] in excluded
print(json.dumps({'status':'INDEPENDENT_NESTED_GAP_CERTIFICATES_ACCEPTED','cases':len(seen),'steps':steps,'excluded':excluded},indent=2))
