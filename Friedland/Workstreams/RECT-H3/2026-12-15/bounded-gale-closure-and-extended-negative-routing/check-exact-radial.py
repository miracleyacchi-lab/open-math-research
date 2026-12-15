"""Exact endpoints for the small-contact argument. No numerical inference of (8)."""
from fractions import Fraction as F
assert F(1996,3996)-F(2,979)>F('.49')
assert 3/F('.49')<F('6.13')
assert F('6.13')*F('.0271')/F('1.998')<F('.084')
assert 2*F('6.13')/F('.916')<F('13.4')
assert F('13.4')*F('.0271')+F('.001')<F('.365')
print("small-contact rational endpoint checks passed")
# Coefficient identity in p,D,N,r,s,w,c,nu,j: use N=p+D+r and p=s+w
# to cancel without assuming anything about the generic defect.
for s in range(1,9):
    for w in range(1,9):
        p=s+w
        for D in range(1,9):
            for c in [p,p+1]:
                r,j,nu=29,2,3
                N=p+D+r
                dimU=nu+r*w-c*p+r*j
                assert p*(N-p+c)-nu-r*(2*w+j)==r*s+p*D-dimU
print("ambient identity arithmetic smoke checks passed (1024 supplied tuples; not geometric witnesses)")
