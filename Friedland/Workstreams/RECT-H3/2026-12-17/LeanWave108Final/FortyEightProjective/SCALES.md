# The two scales in LIFTS and survival in the all-radial quotient

This is the *local* projective passage in **LIFTS** lines 5–22 and
**FORTYEIGHT** §2 lines 112–125, after the actual Jacobian calculation
in LeanWave108/FortyEightConormal. The fixed revisions are
d6821a71:uniform-high-rank-contact/LIFTS.md (2026-12-15) and
58927f72:fortyeight-and-hall-windows/FORTYEIGHT.md (2026-12-16).
All new theorems are in
RectangularH3.FortyEight.Mixed.

## M / Lean

Write x,y for the factors at one fixed label t, G for the affine radical
of the pair Hessian H restricted to ker D, and
A = {(αx,βy) : α,β ∈ ℂ}. Let T be any conormal at the marks, i.e.
JᵀT=0 for the displayed three-factor Jacobian. In the following,
J denotes the original Jacobian, **not** a single contact plane.

1. **scales_in_radical**: A is contained in G. In fact both D and H
   kill A, without any maximum rank hypothesis. The D evaluation on
   (αx,βy) equals α+β times the third-axis equation of JᵀT.
   The H outputs on the two factors are respectively β times the
   first-axis and α times the second-axis equations. Both assertions
   are obtained by the actual indexed contractions, not assumed.
   If x,y are both nonzero, **scales_two** proves dim A = 2.

2. **exact_scales**: Suppose R is a subspace of pair matrices and
   im(dRₜ) ∩ R = span{x⊗y}. With x,y nonzero the kernel of the
   pair derivative followed by projection modulo R is exactly A.
   Indeed, if the lift of (u,v) is d x⊗y, then
   yⱼu = (d yⱼ−vⱼ)x and xᵢv = (d xᵢ−uᵢ)y. Choose one nonzero
   coordinate in each mark. The converse follows since a scaling
   lifts to a multiple of the radial. With R the span of **all**
   marked radials, the intersection hypothesis is precisely the output
   of the archived Transverse28.transverse28 on its open (with label i,
   coordinate choices and r−1 ≤ (a−1)(b−1)); neither a general
   transversality axiom nor a claim for coincident arbitrary marks
   is made. The new modules do not recompile that old dependency.

3. **radical_dimension**: under these same conditions the image of G
   in the all-radial quotient has dimension exactly dim G − 2.
   The theorem is written additively, so truncated subtraction never
   hides a missing lower bound. This also justifies the Hessian
   restriction on the projectivized pair: D and H annihilate A, and H
   is symmetric by the two identical mixed entries in pairH.

4. **true_survives**: At maximum Jacobian rank, for any true global
   relation u in ker J whose first velocity at t is not in span{x},
   the lifted class modulo R belongs to that image of G **and is
   nonzero**. The membership uses true_radical; nonvanishing uses
   exact_scales and the first-velocity condition. A nonzero affine
   velocity parallel to x would not suffice.

## O

The nonstationary witness itself (STATIONARY_FOURIER) is not inferred.
The use of transverse28 here is an exact matching hypothesis, not an
already integrated invocation. No statement equates the entire local
radical with the image of global relations. The simultaneous ranks of the
sum S, numerical exits and full H3 are separate obligations. This is
not an additional closed PaperInputs field.

## C

See REPLAY.md for the split source locations, build order and measured
checks. The text comparison in the earlier packet only verifies the
Jacobian display; the two new modules prove their own statements in Lean.
