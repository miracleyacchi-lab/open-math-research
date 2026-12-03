"""Independent rational certificate checker. Does not import audit.py."""
from fractions import Fraction as F
from math import gcd
from pathlib import Path
import json

def box(z,n=220):
    s=sum((F(2,2*k+1)*z**(2*k+1) for k in range(n)),F(0))
    return s,s+2*z**(2*n+1)/(1-z*z)
l2,u2=box(F(1,3)); l54,u54=box(F(1,9))
lo,hi=2+l54/u2,2+u54/l2
assert 2<lo<hi<3 and F(1,2)<l2<u2<1
assert 1<2*l2+l54<2*u2+u54<2
assert 336*30**5<5*2**31
# For t=m/2^40>=1, m/2^32=256t,
# 4/2^32+3+3log2(m) <124+6(t-1) <256t.
assert F(4,2**32)+3+3*40<124<256 and 6<256
r=json.loads(Path('verification.json').read_text())
U=2**40
assert r['matveev_initial_cap']==U
for step in r['steps']:
    assert U==step['U']; N=U**3; assert step['N']==N
    p,q=step['p'],step['q']; assert q>N and gcd(p,q)==1
    E=max(abs(q*lo-p),abs(q*hi-p)); assert N*E<1
    V=step['new_U']; assert 0<=V<U
    assert (1-N*E)*2**(V+1)>=12*q
    U=V
assert U==r['final_cap']==27
# Positivity of algebraic comparisons, by coefficients after safe bounds.
# 1-18y-19y^2 >0 on [0,1/64].
assert 1-18*F(1,64)-19*F(1,64)**2>0
assert F(1,3)-F(2,3)*F(1,8)-F(1,8)**2>0
assert F(2,3)-F(1,3)*F(1,64)-F(1,64)**2>0
assert 1-2*F(1,2)**2-F(1,2)**5>0
# Independent sieve for duplicate-supply witness.
N=279073; s=bytearray(b'\x01')*(N+1); s[:2]=b'\x00\x00'
p=2
while p*p<=N:
    if s[p]:s[p*p:N+1:p]=b'\x00'*(((N-p*p)//p)+1)
    p+=1
assert all(s[x] for x in (7,13,139537,279073))
assert (2**54+1)%(13*279073)==0
assert (279073+1)//2==139537 and (139537+1)%7==(13+1)%7==0
# Exhaust residue classes. k periodic mod4, j-1 mod4 (q=3 or 5 separate).
rc=0
for k in range(3,7):
    for q in (3,5,1,2,4,7,8,11,13,14): # units modulo 15 and special primes
        for j in range(2,6):
            M=2**k*q**(j-1); T=M*q
            assert M%3==2 or M%5 in (1,4) or T%3==2 or T%5 in (1,4)
            rc+=1
print(json.dumps(dict(status='INDEPENDENT_INTERMEDIATE_CUT_CERTIFICATE_ACCEPTED',steps=len(r['steps']),final_cap=U,modular_cases=rc,prime_witnesses=4),indent=2))
