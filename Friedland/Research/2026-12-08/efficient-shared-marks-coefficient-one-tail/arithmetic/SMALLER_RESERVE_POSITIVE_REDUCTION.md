# A smaller reserve can use the critical slack: conditional near-square reductions

2026-12-08 JST. The core and ceiling calculations below are proved. The required new family-rank lemma is stated explicitly as a condition and is not claimed established. This changes the reserve mechanism in `EQUAL_RESERVE_CORE_OBSTRUCTION.md`.

## 1. Separate the surplus from the guaranteed row count

The actual one-block row surplus is still

\[
\gamma=4k-a\nu,
\]

but suppose only rho<=gamma independent equations per block are to be guaranteed on an arbitrary residual rho-plane. One may then reserve codimension rho, rather than gamma, in each of the three core factors. The old Borel confinement, if the actual ideal detectors can be supplied, applies to rho-planes. A theorem of that kind would leave conormal at most [K-rho*q]+. Its sufficient inequality is

\[
\boxed{K-Z+(\gamma-\rho)q\le\sigma.}
\tag{1}
\]

Thus discarding some surplus rows costs (gamma-rho)q, but the smaller reserve can decrease the core defect. Neither term may be ignored.

## 2. An exact one-dimensional-long-support core

Take nu1, h=(a-1)/2, and reserve

\[
\rho=h-1=(a-3)/2,
\qquad p=a-\rho=(a+3)/2.
\]

Both mixed long supports are one dimensional. Suppose 1<=k<=p and take k independent mixed first factors. Their actual full core tangent rank is a+2rho*k: the first arms span the entire starred long/long cell, and each long arm contributes rho*k in a distinct tensor sector. Therefore

\[
\boxed{K=ah^2-a-2\rho k
=\rho\{a(h+1)-2k\},\qquad K-Z=a(k-1).}
\tag{2}
\]

This is an exact restricted-core calculation, even though its expected tangent count is defective. It is valid for all the parameter values below.

## 3. Arbitrary first dimensions in two residue classes

Let a>=7 be odd with a=3 modulo four. Define

| a modulo 8 | Target m* | gamma | k | gamma-rho |
|---:|---:|---:|---:|---:|
|3|a^2|(a-1)/2|(3a-1)/8|1|
|7|a^2-2|(a+3)/2|(3a+3)/8|3|

In both cases h=(a-1)/2 is odd, q*=(m*-h)/2 is an integer, k<=p, and

\[
\boxed{q_*=a(h+1)-2k,\qquad K=\rho q_*.}
\tag{3}
\]

Indeed solving (3) for m gives m*=a^2+h-gamma, which is precisely the table. The point count aq*+k is the critical rank. This can be checked without a ceiling scan: its exact slack is

\[
\boxed{\sigma=a(k-1)+(\gamma-\rho)q_*,}
\tag{4}
\]

and direct substitution gives sigma=(7a^2-11a+2)/8 in the first row and sigma=(15a^2-11a-18)/8 in the second. Both lie in the interval 0<=sigma<a+2m*-2 in their stated residue classes. Thus (1) holds with equality.

Consequently a new actual rho-plane detector theorem at these common marks would prove full span for all first dimensions in the displayed two residue classes at their specified near-square widths. The equal-gamma reserve obstruction does not exclude this reduction. It does not by itself prove either target, nor does it give a whole tail: later critical-surplus changes must be checked separately, and the guaranteed row count cannot exceed the actual surplus.

## 4. The exact geometric question

Normalize the mixed points to (e_l,*,*) for 1<=l<=k. Fix rho independent first covectors annihilating their first-factor span, and all rho unused long covectors in each long factor. The space of possible first covectors is large enough because a-k>=rho.

The missing assertion is: for every rho-dimensional residual subspace of this actual core conormal, there is one actual pure head block, with the same mixed marks, whose Schur restriction has rank rho. Equivalently the existing Borel argument could be used after exhibiting nonzero augmented minors for every size-rho lower ideal in its fixed unused-coordinate sector, on one common restricted-mark open.

The homogeneous matrix and actual inhomogeneous response are the same literal star matrices displayed in Section6 of `EQUAL_RESERVE_CORE_OBSTRUCTION.md`. The old disjoint scalar-copy construction does not establish these minors at a=2rho+3. In particular it is insufficient to count all surplus rows, or to give each two-slice gadget two abstract independent equations while leaving their common first-factor covectors unchecked.

This isolates an explicit, arbitrary-dimension detector problem with a completely balanced global count. It supplies no literature-priority or Lean-formalization claim.
