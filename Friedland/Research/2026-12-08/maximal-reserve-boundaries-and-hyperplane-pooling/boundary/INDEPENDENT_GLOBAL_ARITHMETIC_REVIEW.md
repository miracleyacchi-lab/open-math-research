# Independent review of the new boundary arithmetic and scope

2026-12-08. Reviewer: boundary-detector agent. Reviewed root file
`../root/NEAR_QUADRATIC_BOUNDARY_AND_BANDS.md`, SHA256
`c8aaceddf50d2cb3bb0e60ab92f6a4bed9c6cf138f18cffff6bdbac0a134a092`.
Outcome: PASS for the displayed mathematical implications, conditional
only on the stated pinned one-width border and cross-head theorems and
the separately reviewed new detector theorem.

## Algebra checked independently

For a=2s+1, j=s mod4, k=(3s+j)/4, rho=s-1 and gamma=rho+j,
the formula m0=a^2+1-j has parity s. Direct expansion gives

`q0=(m0-s)/2=a(s+1)-2k=2s^2+(3s+2-j)/2`.

The actual star-line core tangent has one A-sector of dimension a and
two distinct long-arm sectors of dimension rho*k each. Thus its actual
conormal is exactly `rho*q0`; the argument does not use the expected
core dimension when k>1.

For r0=a*q0+k and D0=a+2m0-2, re-expansion gives

`sigma0=r0*D0-a*m0^2=a(k-1)+j*q0`,

`8*sigma0=(3+4j)a^2-11a+6j-4j^2`,

`8*(D0-sigma0)=(13-4j)a^2+19a+4j^2-22j`.

The latter is positive for every permitted a>=9 because its quadratic
coefficient is at least one and its constant term is at least -30.
Nonnegativity of sigma0 follows from k>=3 and q0>0. Therefore the
constructed count is precisely the ceiling, not a larger upper bound.

At the same-parity increment m=m0+2ell and r=r0+a*ell, the slack changes
by gamma*ell, while the denominator changes by 4ell. Hence the strict
condition `(gamma-4)ell<Delta0` and the integer last index
`floor((Delta0-1)/(gamma-4))` are correct. The strict minus-one endpoint
is essential. The only gamma<=4 case here is a=9,gamma=3, whose even
sources remain critical for all ell.

For the inherited width-one border, the source budget excess is exactly
`q+k-s*ceil(s/2)>0`, since q>=q0>s^2. The candidate target slack is
`sigma+m+2k`. Its initial distance to the next rank is consequently
`Delta0-m0-2k+2`, yielding precisely the displayed polynomial (15).
It is positive for j=0,1 and negative for j=2,3 in their allowed residue
classes. The target's increment coefficient is gamma-2, so (16) uses
the correct strict endpoint. Its covered source is also critical;
the comparison of the two positive initial gaps and two slopes is valid.

For a=9, the initial bridge gap is 67 and its slope is one, yielding
ell<=66 and odd widths through 215. The pinned nu3 configuration has
h=5,k=7,gamma=1,p=8,b=4,T=2 and actual expected core dimension
`225-7*17=106`. Its first odd width is 5+2*106=217. The critical surplus
is one at and beyond that width because `a(a-2)^2=441<=2m+7`.
Thus the two parities meet without a missing width at 216 or 217,
and every integer m>=82 is covered in first dimension nine.

## Geometric and logical scope checked

The detector theorem guarantees rho conditions per block, even when
gamma>rho. The root file uses only `[K-rho*q]_+`, which is justified by
`BOREL_WITH_EXTRA_RESIDUAL_ROWS.md`. It makes no full-gamma or exact
generic-corank inference. The same first-mark rank open intersects the
finite ideal-detector opens in the same fixed-support mixed family.

The original cross-head reconstruction is required before concluding a
full original tangent rank, and the root file retains it explicitly.
The grid bound is correctly applied to an ORIGINAL maximal Jacobian
minor of degree at most 2am^2, giving fixed factor coordinates before
the arbitrary target tensor. The subsequent generic-rank equality uses
dominance and the strict (r-1)-secant dimension bound. It does not claim
rank at most r for every tensor.

The previous equal-gamma-reserve obstruction is not contradicted: for
j=0 the first width is a^2+1; for j>0 the reserve is rho<gamma. The
same-parity finite bands and the consecutive-width intervals are
correctly distinguished. Neither closes all lower widths or the
original square parent.

## Verification scope

The review rederived the displayed algebra and inspected
`../root/check_boundary_arithmetic.py`. The root's 505 integer controls
are not independently replayed here, since the symbolic identities and
inequalities were checked directly; their execution remains attributed
to the recorded root run. No geometric Lean or formal acceptance is
claimed.

## Historical-scope refresh

The root file's Section 6 was subsequently amended to retain the stronger
prior project results: all widths m>=9 at a=9, all widths m>=11 at a=11,
and all widths m>=13 at a=13. The corresponding pinned source blobs are
`d88afc9b9bd874afc99f518b2fe2c6d2718a5962`,
`354a68f3a765028a3a778e8095db0d75b9b85018`, and
`b3e7dae1f6ecf0d66eb04d8ba2634d346ce26745`.
The amended Section 6 and updated file hash were reread for this review.
Its displayed arithmetic is unchanged. In particular, the a=9,m>=82
corollary is an alternate proof and consistency check, not new coverage;
the uniformly included a=11 and a=13 boundary instances likewise do
not add to their previously proved all-width coverage. The present
review does not independently replay those historical certificate
suites. All mathematical findings above remain unchanged.
