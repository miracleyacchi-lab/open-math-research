# Width exit: common exterior labels and correlated varying ratios

This is a paper lemma over the reals (or an infinite field of characteristic
zero after extending to its algebraic closure for the dimension counts).
It applies to a normalized actual FREE_M/WIDE_FREE cluster; it does not
assume that its exterior first and second factor evaluations are independent
random matrices.

## Fixed-block hypotheses

There are k owners of s distinct generic own marked pairs in A x B of
dimensions a,b, with 2s+1 <= a <= b and a+b-2=L. Let r=ab-E, with
N exterior pairs freely variable and disjoint from fixed labels and from
the pinned shared edge. Owner i has a space V_i of forms F_i on A x B
annihilating both its own spans and satisfying its fixed radial and transfer
equations. It has dimension N+d_i, d_i>=0, before exterior equations.
The fixed exception map on any support I with >=2 owners has rank at least
sum_I d_i; sum_i d_i <= mL, k<=K. A singleton nonzero support is ruled out
by the fixed equations and its exterior radials. For distinct i,i' the
matrix homogeneous space after imposing both sets of own markings and
the fixed radial conditions of i has dimension at most

  [N+E-f(2s)+1]_+,  f(u)=u(L-u+1).

Suppose N>mL+2aK+b, N>=4a-6, f(2s)-E>mL+K+2.
Then for generic actual exterior pairs the exception and exterior
equations together have zero kernel.

In the shared-edge specialization the displayed two-owner dimension
bound follows without knowing generic positions of the ordinary tests.
Drop all transfer equations and the one centre radial, including its
replacement if it was divided. The remaining fixed pairs consist of the
two actual owner groups and r-N-2s-1 or more untouched independent pairs
(modulo the two own spans); the undeformed anchors are ordinary marked
pairs. Their scalar evaluations are generic independent up to capacity,
because decomposable evaluations span the dual. Subtract their count
from (a-2s)(b-2s). This is valid also when the other owner is not an
endpoint. In an unpaired block keep the same upper bound by allowing
one radial to be dropped. The analogous one-owner plus one exceptional
label test has available dimension at most [E-f(s+1)+1]_+ after all
radials (including exterior). Thus the usual negative-layer
f(s+1)-E>=1 rules out singleton support.

## Quantifiers and relative dimension

Freeze a generic fixed block and generic exterior first factors x_l.
Exterior second factors y_l are still free. To exploit label permutation,
first consider the base with all (x_l,y_l) variable: if its generic kernel
were positive dimensional, its projectivization over the generic
constant-rank open would be irreducible (a projective bundle).
Permuting the freely variable exterior *pairs* preserves it, with
all pinned marks held fixed. At its generic point, all fixed sublist
evaluation ranks are therefore the same at every position; the
same holds for whether a fixed coefficient ratio agrees at two given
positions. One then estimates dimensions relative to generic x_l.
No assertion of symmetry after fixing a particular x_l is needed.
The owner support I is generic on the bundle. A nonzero F_i cannot
have zero F_i(x_l,-) at every position since the x_l span A.

If all evaluations in I are independent, after fixing the matrices
each y_l loses |I| dimensions. Exception-map rank gives projective
matrix dimension at most |I|N-1; total relative dimension is negative.

Otherwise select a minimal uniform dependent sublist of size j>=2.
The projective relation at each position is unique with all coefficients
nonzero. For dominance it is enough to track this sublist after dropping
the other matrices and all exception conditions: every generic hypothetical
point gives a point of this relaxed incidence, with exterior cost
(j-1)N. This counts a selected incidence branch; it does not claim that
all points satisfying the relaxed equations have these evaluation ranks.

### Constant coefficients

Choose a projective relation at cost j-1. Since the exterior first
factors span A, the matrix relation holds globally. Eliminate one
matrix. The remaining matrices prescribe one of their number on both
its own marked spans and those of the eliminated owner. The bound
in the hypotheses applies to that affine fibre, of dimension <=
N-mL-K-1. (This last upper bound is positive by the large N assumption.)
The other j-2 matrices have combined dimension at most
(j-2)N+mL. Count common projectivization and subtract the exterior
codimension (j-1)N. The resulting relative bound j-K-3 is negative.

### A genuinely varying ratio

Choose two indices whose coefficient ratio r_l varies. Symmetry on
the irreducible bundle makes the r_l pairwise distinct at its generic
point, since any equality identically true at one distinct pair is so
at all pairs. Set g=a-s. Let U,U' be the two g-dimensional first
annihilator spaces of the owners. The weighted evaluations, which
shall be written as U(x_l) and r_l U'(x_l) after dividing by the
nonzero coefficient of the first of the two matrices, meet in
dimension at most one. Indeed two independent common words give
independent linear forms L_1,L_2 and M_1,M_2 with
L_i(x_l)=r_l M_i(x_l) for every l. The quadratic L_1 M_2-L_2 M_1
has symmetric rank at most four. The nonzero symmetric forms of
rank <=4, modulo scale, have dimension at most 4a-7: parametrize
their rank h<=4 image and then a nondegenerate symmetric form on it.
Each generic x_l imposes one scalar condition on every fixed
nonzero quadratic, so N>=4a-6 kills all such quadratics by incidence.
Thus the displayed quadratic vanishes identically, and unique
factorization yields L_i=mu M_i with the same nonzero mu.
A nonzero linear form vanishes at at most a-1 of the generic x_l.
At least two r_l must then equal mu, contradiction.

The sum of the two weighted evaluation spaces has dimension >=2g-1.
Take a nonzero minor on 2g-1 evaluation positions, so the projected
sum has exactly that dimension. Each projected summand retains
dimension g: every g-sublist evaluates injectively on either of the
fixed annihilator spaces by generic actual x_l, and weighting by
nonzero scalars preserves this. This also handles the case where
the original intersection on *all* positions is zero. The intersection
on the *selected* positions is exactly one. There are only finitely
many choices of positions, so choosing the minor does not add
continuous dimension.

Fix all the projective relation coefficients on these positions at
cost (j-1)(2g-1), and fix the other j-2 forms. The fibre for the
chosen two forms injects into the intersection of two tensor-product
spaces on the selected positions. This intersection is the tensor
product of the two intersections by choosing adapted bases in both
factors. The first intersection has dimension one, the second
dimension b-2s by actual independence of the two owners' own second
lists; hence the fibre has dimension <=b-2s, even after discarding
the remaining fixed tests on the two forms. The total bound relative
to freely varying exterior second factors is

  -N + mL + (j-1)(2g-1) + b-2s -1 < 0.

This counts the coefficients on the selected positions even if
algebraically correlated with the matrices; treating them as free
only enlarges dimension. There is no additional coefficient count
on the remaining positions, where only the genuine rank-j-1 cost
for the second factors is used.

## Common placement

First apply this lemma in the single shared-edge normalization for
each paired block, simultaneously for both halves: the two zero
parameter half-block conditions are nonempty opens in the same
normalized pair-and-direction space. This uses exterior freedom
separately for each half, not the assumption that its exterior
labels are free conditional on the requirements for the other half.
A block rank minor nonzero at that limit is nonzero for some nonzero
normalization parameter. The row subtraction and division of the
centre radial are equivalent there, so the original block full-rank
condition defines a nonempty open in the original common mark space.
For multiple blocks intersect those opens in that space, not their
different normalized specializations. This applies when paired blocks
are disjoint and genuine transfer columns only couple the paired
endpoints, with all exception sums internal. A full minor of the
common regularized column list then persists at nonzero genuine
transfer deformations. This conclusion needs the inherited column
provenance: the actual normalization subtracts the own row or
column before dividing, leaves the other radial unchanged, and the
resulting genuine difference columns have no external spill. An
abstract construction of transfer maps without that provenance is
not sufficient.
