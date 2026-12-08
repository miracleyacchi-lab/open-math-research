# Independent audit of auxiliary growth and the full-face obstruction

Date: 2026-12-08.

Reviewed ../core/GLOBAL_GROWTH_LIMITS.md, frozen SHA256
b1ba4706d522afba4115fe18d1013eb82799103f0f6456db5e2db07a4d2d04e6.

**Conclusion.** The general auxiliary growth, the unconditional
full-face obstruction, and its stated width-two exactness are valid.
No change to the reviewed proof is needed.

## 1. General third dimension

For \(\nu\ge2\), the operation
\[
(B,q,E)\longmapsto(B+2,q+2,E+\nu-2)
\]
is correct. The two new third-arm pairs leave two covectors with
first-factor directions \((1,0),(1,1)\). Existing pure and matched
mixed second arms kill their \(e_0,e_1\) evaluations. Each remaining
coordinate is killed by one globally shared first-arm-only label
\((f_0+f_1,e_j)\). There are \(\nu-2\) such labels in total,
not separate labels for each plane. For \(\nu=2\), none is needed.

The added dimensions are
\[
4g\nu=2g\nu+4g+2g(\nu-2).
\]
The common-variable product of old and new nonzero minors ensures
simultaneous rank despite shared full-point first and third factors.
At \(q=B-1\), direct parameter counting gives exactly
\[
2E=(\nu-2)B-\nu+4-4g,
\]
which the growth operation preserves.

## 2. The full-face obstruction

The old spanning columns still span the entire old face inside
the enlarged tangent span. Modulo that face, an old point contributes
only \(x_i\otimes F\otimes z_i\). A new point contributes exactly
the full derivative at \((u_j,\pi_F(v_j),w_j)\), irrespective
of its old second-factor tail.

Its projected contribution has dimension at most \(A+C+h-2\),
including when a projected factor vanishes. Thus
\[
\operatorname{codim}V\ge
[hAC-hr-K(A+C+h-2)]_+
=[KB+\sigma-\sigma']_+.
\]
The equality is an exact expansion of the two surplus definitions.
No generic-position assumption is required for this lower bound.
If \(\sigma'=0\), \(K>0\), and the old face spans, then
\(\sigma\ge0\) and the lower bound \(KB+\sigma\) is strictly
positive. The proof correctly concludes failure of this extension
mechanism, not defectivity of the enlarged format.

## 3. Exact width-two range

For \(h=2\) and \(A,C\ge2\), the quotient is an actual pair
system with \(K\) full points and **external count \(E=r\)**.
The retained pair theorem therefore gives
\[
\operatorname{codim}_{\rm gen}V
=f_2(\min(A,C),\max(A,C),K,r).
\]
The old full-face minor and local pair minor pull back nontrivially
to one parameter space and can be multiplied. This proves
attainability while allowing old spanning witnesses to vary on their
full-span open. It does not assert optimal quotient rank for every
individually fixed old witness.

For \(2\le K\le\min(A,C)\), the precise branch is
\[
[2AC-K(A+C)-2r]_+=[KB+\sigma-\sigma']_+.
\]
The note correctly excludes the zero/one-own and overmarked branches
from this simplified expression. The example
\((6,8,6;r=16)\to(6,10,6;r'=18)\) has both surpluses zero
and exact generic extension conormal \(2\cdot8=16\).

## 4. Scope checked

The completed core proof enlarges a partial auxiliary system, not
a full old tensor face plus new original points. The cited one-sided
seed-descent construction also changes first-factor subspaces while
splitting another factor. Neither satisfies the unchanged-full-face
hypothesis. This checks the distinction between the constructions;
it is not an independent reproof of the separate descent theorem.

The obstruction leaves open moving old points out of their old
face, using partial systems, and allowing mixed first factors to
cross between proposed clusters. No all-format conclusion follows
from this growth tile alone.
