# Independent geometric audit of the short-head tail and threshold 43

2026-12-07 JST. This is a paper-level audit of actual tangent constructions.
It contains no new rank scan, Lean verification, or literature-priority claim.

## Finding and scope

The inherited short-head theorem for every `d >= 4`, every
`1 <= K <= floor(d/2)`, and every width on the `K` plateau passes this
independent geometric audit. In particular, the arbitrary prescribed ordinary
kernels and the pooled extra block can be realized jointly by actual factors.
The proof does not require independently general residual spaces to arise
from several pairs inside one ordinary block: every ordinary block has just
one target scalar, and its own actual parameters.

The three regimes in `continuation_quota/EVEN_THRESHOLD_43.md` satisfy the
geometric hypotheses reviewed here and in the preceding component and
unbalanced-quota audits. No additional geometric hypothesis is needed when
lowering the arithmetic threshold from `s >= 100` to `s >= 43`.
Together with that arithmetic proof, the conclusion is full literal tangent
span at the expected count for all `a = 2s >= 86`, `m >= a`, and therefore
the exact bounded integer witness for those formats. The arbitrary odd-axis
and remaining small-even cases are outside this conclusion.

## Sources

All repository sources below were read at commit
`34cb28c2c7df8f5ec1212952f7b5f261f2d2b831` of
`miracleyacchi-lab/open-math-research`.

| Source | Git blob |
| --- | --- |
| `assigned-short-head-blocks/PROOF.md` | `8605c6645a94de1502ae405d96b07fd251752e2e` |
| `segre-linear-section-kernels/PROOF.md` | `30ef92fecf2cd97eb6eca811d30ef2594cf51bf9` |
| `assigned-quadratic-tail/PROOF.md` | `9b488cb3ce3cab1ab112b08b65875f0d472e6167` |
| `uniform-quota-band/PROOF.md` | `e0dcb111786ec276ae6d090006c1ff9133ed0344` |
| `asymmetric-quota-bridge/PROOF.md` | `441e19036c0e8e9aaf81373faa04018be879c618` |
| `disjoint-component-core/PROOF.md` | `777db9b002c1699bb7a6da7c90e9f330f6058ab2` |

The first source is local at `continuation_sources/short_head_tail.md`.
The Segre and quadratic dependency copies are in `deps/` below this directory.
The corresponding stable repository URL prefix is
<https://github.com/miracleyacchi-lab/open-math-research/tree/34cb28c2c7df8f5ec1212952f7b5f261f2d2b831/Friedland/Research/2026-12-07>.
The cohomology input was also checked against the Stacks Project,
[Lemma 30.8.1](https://stacks.math.columbia.edu/tag/01XS).
The smooth-section argument below explains explicitly how the finite base
locus is handled; it is not an invocation of base-point-free Bertini at the
marked points.

## 1. Definitions and the actual strip reduction

Set `s = d+1`, `a = 2s`, and decompose the first factor into two-planes
`A_i`. The two long factors consist of a common `d`-dimensional core and
matching head blocks of total width `m-d`. There are `K` marked points with
long factors `(e_l,e_l)`, `0 <= l < K`; their first factors have components
`(1,lambda_il)` in every pair. Thus their first arms impose exactly the
marked diagonal conditions on every scalar core matrix.

In a head block of width `B >= 2`, pair `i` has `B` pure points with
invertible head matrices `P_i,Z_i`, arbitrary core tails, and distinct first
slopes. The total number of points is

\[
r=s(m-d)+K
 =\left\lceil\frac{sm^2}{m+d}\right\rceil,
\qquad K=\left\lceil\frac{sd^2}{m+d}\right\rceil.
\]

For pair `i`, changing the long-factor bases to its own pure vectors plus
the core makes all pure-by-pure entries vanish: two distinct pure slopes
kill off-diagonal entries, and first arms kill diagonal entries. This also
kills entries between different head blocks. The remaining strip unknowns
in this block are `2dB` scalar coordinates. Every external pure point gives
the exact two-vector equation

\[
\sum_t\alpha_t w_t\phi_t(V)
 +\sum_h\beta_h w_h\psi_h(U)+F_i(U,V)=0,
\qquad w_t=(-\tau_t,1).
\]

There are `dB` external points, so the strip system is square. To prove its
determinant is a nonzero polynomial for a designated pair, take its heads
equal to the identity and tails zero. Give every external pair the same
head derangement `t -> t+1 mod B`. At each row and column, the `d` external
differences can be independent bases, and the two endpoint slopes differ.
The square system then solves uniquely. Separate determinant witnesses for
the different pairs are sufficient here: all are polynomial opens in the
same irreducible unrestricted head/tail space.

For a designated scalar, set `tau_t = theta + epsilon*kappa_t` with
distinct `kappa_t`, and write `phi' = epsilon*phi`,
`psi' = epsilon*psi`. Contracting against `(0,1)` and `(1,theta)` gives a
coefficient matrix independent of `epsilon`, with right sides
`-epsilon F_i(0,1)` and `F_i(1,theta)`. Hence its leading strip solution
depends only on that scalar. Multiplying mixed head rows by `epsilon`
removes the bounded core-tail corrections and every nontarget pair's
contribution. This is a rational limit of actual equations, rather than
an independently assigned head map.

## 2. The generic Segre-section lemma is valid

Let

\[
S=\{F\in\operatorname{Mat}_d(\mathbb C):F_{ll}=0\ (l<K)\},
\qquad Q=d^2-K.
\]

For a generic `ell`-plane `L` in `S`, with `0 <= ell <= 2d-3`, put

\[
Y_L=\{([u],[v])\in\mathbb P^{d-1}\times\mathbb P^{d-1}:
                 F(u,v)=0\text{ for all }F\in L\}.
\]

The stated smoothness, irreducibility, evaluation spanning, and linear
spanning of both projections follow as claimed. Here are the points needed
for the later simultaneous construction.

First, the base locus of `S` consists exactly of the `K` marked coordinate
pairs. A nonzero rank-one matrix supported on the marked diagonal can have
only one nonzero entry. Away from those points, the incidence of `ell`
ordered sections vanishing at a point is a vector bundle over the smooth
open subset of the product. At each marked point, the `2d-2` off-diagonal
row and column coefficients give all cotangent directions. Thus an open
set of tuples has independent differentials at every marked point.

Restrict the universal incidence to this parameter open. It is smooth also
above the base points, and is proper over the parameter space. Characteristic
zero generic smoothness, followed by removing the proper image of the
nonsmooth locus, gives smooth fibers everywhere on a nonempty parameter
open. They have pure codimension `ell` and are nonempty because they contain
the marked points. This supplies the regular-sequence hypothesis for Koszul.

Write `n = 2d-2`. For every positive integer `j`, the line bundle
`O(-j,-j)` has no cohomology in degrees below `n`: each projective factor
has only degree-zero or top cohomology, and a negative twist has no degree
zero sections. In the Koszul resolution of `O_Y`, the potential top terms
have total degree `n-j >= 1`, since `j <= ell < n`. Therefore
`H^0(O_Y) = C`. Smoothness plus connectedness implies irreducibility.

Twist the Koszul resolution by `O(1,1)`. The degree `(1,1)` forms vanishing
on `Y` are exactly `L`; the higher negative terms cannot contribute another
degree-zero relation. Since `Y` is reduced, its rank-one evaluations span
`L`'s annihilator in the full matrix dual, and after restriction to `S`
span a space of dimension `Q-ell`.

If the first projection lay in a hyperplane `alpha(u)=0`, all forms
`alpha tensor beta` would belong to `L`. The locus of `L` containing such
a `d`-plane is closed, by projective incidence. It is proper: any `L`
contained in the off-diagonal matrix space contains no such nonzero
`d`-plane. There are off-diagonal `ell`-planes throughout the required
range. The same applies to the second projection. These two open conditions
intersect the smooth-section open in the irreducible Grassmannian.

No assertion of dominant projections is needed. Linear spanning is exactly
what the inverse-basis construction uses. The nonzero affine vector-pair
space above `Y_L` is irreducible, being a pair of punctured line bundles.

## 3. Exact prescribed scalar kernels coexist within one ordinary block

Fix one target scalar and an ordinary block. At the repeated-derangement
witness, its external edge pairs `(U_e,V_e)` are independent actual tail
variables: fix the target tails to zero and vary the external tails.
Put every edge pair on the affine nonzero-pair space above `Y_L`.

For the tail range `2K <= d`, select `K` row labels and `K` disjoint
column labels. The `2KB` selected edges are distinct even though the
external head derangements coincide. Their evaluations can have rank
`Q-ell` whenever `2KB >= Q-ell`, because the evaluations of `Y_L` span
the entire annihilator.

Every required basis and selected inverse-basis minor is a nonempty open
on the same product of edge-pair spaces. For example, the selected rows
of `V^{-1}(e_0,...,e_{K-1})` are invertible precisely when the other
`d-K` basis columns and those marked coordinate vectors are a basis.
The projection's linear span permits choosing those columns, and then
completing to a basis. The same argument applies to `U` and the columns.
Individual nonempty rank and basis opens intersect because this product
is irreducible. It is unnecessary for the projections to be dominant or
for the desired basis to have arbitrary predetermined vectors.

Scale `U_e` by `delta` off the row selection and `V_e` by `delta` off the
column selection. A row residue scales only by the `U_e` multiplier:
the `V_e` multiplier in the evaluation cancels the inverse-basis
multiplier. Likewise a column residue scales only by the `V_e` multiplier.
Thus the `delta=0` limit consists of the selected evaluations, up to
invertible coefficient blocks and nonzero endpoint slope differences.
At generic nonzero `delta`, rank is at least `Q-ell`. Every row still
annihilates `L`, since all edge evaluations do. The kernel is therefore
exactly `L`.

This also proves the spare-width statement. Once `L` has been fixed,
enlarging the block merely allows more independent edge pairs on the same
zero locus. Use enough selected evaluations to retain rank `Q-ell`; all
others continue to vanish on `L`. One is not forced to lower the kernel
dimension just because the enlarged block has surplus rows.

For the adjacent-plateau extension `2K>d`, the same proof selects `K`
row labels and `d-K` disjoint column labels, for a total of `dB`
evaluations. Nothing in the core or Segre argument changes. This validates
the source's continuous-tail cutoff used to define the finite remaining
small-even superset, although that extension is not needed for the
three-regime coverage at `s >= 43`.

## 4. The pooled core map and its subset ranks

Use scalar coordinates

\[
f_{i0}=F_i(1,1),\qquad f_{i1}=F_i(1,2),
\qquad F_i(1,\lambda)=(2-\lambda)f_{i0}+(\lambda-1)f_{i1}.
\]

The mixed core long arms, after deleting radial redundancies, form a map
`C` to a space of dimension `H = 2K(d-1)`. For one scalar component,
the image has dimension

\[
K(2d-K-1)=2K(d-K)+K(K-1).
\]

There is one independent image coordinate for every cell with exactly one
marked endpoint, and one line in a two-dimensional output plane for every
ordered off-diagonal cell whose two endpoints are marked. A scalar from
pair `i` has coefficient vector `(c_i(u),c_i(v))` on the latter plane,
where `c_i(l)` is either `2-lambda_il` or `lambda_il-1`.

For the two scalar components of the same pair the determinant on this
plane is `lambda_iv-lambda_iu`. For different pairs it is also a nonzero
polynomial in independent slopes. With generic slopes all required
coefficients and determinants are nonzero. Hence every two distinct scalar
images span all `H` outputs, including when they belong to the same pair.
For `K=1` there are no double-marked off-diagonal cells; already each
scalar image is all of the output space.

Given dimensions `ell_j <= 2d-3` with total at most `H`, linear Hall–Rado
now provides independent images of `ell_j` vectors from each scalar
space. Its subset inequalities are explicit: a singleton fits because
`K(2d-K-1) >= 2d-2`, and every subset of size at least two fits the full
`H`-dimensional image. Pulling back these independent vectors gives a
nonempty injectivity open on the product of Grassmannians of `ell_j`-planes.
It intersects the Segre-section opens there.

This application uses genuinely prescribable ordinary scalar kernels from
Section 3. It does not infer a shared-core result merely from separate
rank witnesses for pairs inside a common head block.

## 5. One extra block supplies the pooled correction

Suppose `2K <= d`, `q >= 2`, and `2Kq <= Q`. Solve all strips of an
extra head block of width `q` and denote its actual remaining mixed head
map by `D`; it has `2Kq` output rows and depends rationally on the extra
block's actual parameters.

For a chosen subset `J` of at least three scalar components, target one
of them by the slope collision. The leading scaled `D` is zero on all
other scalar components and has rank `2Kq` on the target. This last claim
does not require the small-`ell` Segre lemma: with no prescribed kernel,
unrestricted independent edge evaluations have rank `2Kq` on `S`, since
`2Kq <= Q`. The same basis-open and row/column selection argument applies.

The remaining two components in `J` have full combined `C` image by
Section 4 and zero leading `D` image. The stacked limiting map `(C,D)`
on `S_J` consequently has full row rank `H+2Kq`. A nonzero rational minor
lifts to actual nonzero collision parameter. For each `J` this proves a
nonempty rank open in the same irreducible extra-block parameter space.
There are finitely many `J`, so all these opens and the strip determinant
opens intersect. The witness for different `J` need not be the same
specialization; the intersection argument is legitimate for their
polynomial rank conditions.

Fix an extra block on this common open. If ordinary residual dimensions
are all `R`, with

\[
0\le R<2K,\qquad 2R\le H,\qquad nR\le H+2Kq,
\qquad n=2s,
\]

Hall–Rado gives injection of `(C,D)` on generic `R`-planes in all `n`
scalar components. Singletons fit their core image, pairs fit `H`, and
every larger subset fits `H+2Kq`. These planes can simultaneously be
chosen in the Segre open, since `R < 2K <= d <= 2d-3` for `d >= 4`.

Now construct one ordinary target block for each of these planes, as in
Section 3. Different ordinary blocks have independent actual head/tail
parameters. The extra block has already been fixed. In the leading system
the ordinary head rows have exactly the direct sum of these prescribed
kernels, while the unscaled `(C,D)` rows kill that direct sum. Thus the
entire leading system has full column rank.

### The order of specialization matters

At the repeated-derangement witness, some nontarget strip determinants may
vanish. This is not a defect if the argument is made in the correct order:

1. Take the ordinary-block collision limits over the rational function
   field of unrestricted actual parameters. Each retained leading head row
   depends only on its target scalar and target strip determinant.
2. Form the single global minor using all ordinary blocks and the already
   fixed extra block and core. Specialize target data as above. That minor
   is nonzero, so it is a nonzero rational function on unrestricted actual
   parameters.
3. Intersect its numerator/denominator open with every other strip
   determinant open and the distinct-slope opens. Then specialize the
   collision parameters to nonzero values.

The individual prescribed kernels need not remain exactly the chosen
planes after this last perturbation. The global nonzero minor persists,
which is the property needed. This establishes joint realizability and
avoids imposing all other determinant conditions on a special zero-pair
locus without proof.

## 6. The entire small-K plateau satisfies these hypotheses

At the first width let

\[
m_0=\lceil sd^2/K\rceil-d,\quad W=m_0-d,
\quad Q=2Kb+R,\quad 0\le R<2K,
\quad q=W-2sb.
\]

The arithmetic audit proves `b >= d-1 >= 3` and

\[
2sQ-2KW\le H.
\]

For `q <= 0`, use `-q` blocks of width `b-1` and the others of width
`b`. All are at least two. Their residual dimensions are `R+2K` and
`R`; when shortening occurs, `R<K`, so the largest residual is at most
`3K-1 <= 2d-3`. The total fits `H`. Sections 2–4 apply directly.

For `q>0`, the integer arithmetic gives `2 <= q <= b`, and consequently
`2Kq <= Q`. Use `2s` ordinary blocks of width `b`, with common residual
`R`, and one extra block of width `q`. The required inequalities
`2R <= H` and `2sR <= H+2Kq` hold. Section 5 applies. In both cases
additional width on the same plateau can be placed into an ordinary block
without changing its prescribed kernel. This includes the unbounded
`K=1` plateau. No finite cutoff or rank scan is involved.

## 7. Geometric applicability of the threshold-43 arithmetic

### Small K: `1 <= K <= floor(d/2)`

The preceding entire-plateau proof supplies actual full tangent span for
every `d >= 4`, so in particular for `d=s-1 >= 42`. It handles all
ordinary widths and the pooled correction case, including both boundary
values `2K=d` and `2K=d-1`.

### Intermediate K: `ceil(s/2) <= K <= 2s`

The asymmetric bridge uses `h=d`, hence `e=0`, and only core ownership
counts zero, one, or two. Its scalar block widths and quotas may differ
between the two scalar directions. This is permitted by the audited
blockwise unbalanced construction: it requires only the individual width
at least two, per-block capacity, total label budget, and the local residual
inequalities. The threshold-43 estimates retain those conditions.

When the bridge cap `[n-S]_+` is positive, `n=s-K` is positive even and
at most `K`, and only the first width of the plateau is involved. Thus
there is a partition into single and double components with one mixed
label each. The arithmetic constructs disjoint positive supports within
each component in every head block. This is precisely the hypothesis of
`DISJOINT_COMPONENT_TRANSFER_AUDIT.md`; `e=0` is retained. Lowering the
smallest scalar residual from the original numerical bound to 17 causes
no geometric change: only its nonnegativity and the component total
bound `2(d-1)` enter the component proof. No unrestricted shared-label
transfer is being asserted.

### Large K: `K>2s`

The refined band still chooses

\[
h=d-\lfloor K/s\rfloor+j,\quad
k=K-s\lfloor K/s\rfloor+sj,\quad j\in\{1,2\},
\]

with `1 <= h <= d`, `s <= k < 3s`, `k<h^2`, and `e=d-h>=0`.
Its actual block-label capacity is the same
`L = h-ceil(d/2)`, now at least eight or nine. The core owner counts
are `j` or `j+1`, hence at most three; `Q>6(h-1)` keeps the stated
local core rank and projection bounds valid. The residual targets and
their parity adjustment satisfy exactly the previously audited local
conditions, and increasing a scalar demand only decreases its residual.

The sole new arithmetic choice changes the upper endpoints used to select
width-three token counts. It does not change any actual construction.
The resulting nonnegative integer counts still satisfy the same per-pair
capacities and exact totals and are packed independently in each angle.
Thus the arbitrary-core unbalanced theorem applies without a new
transversality or shared-core assumption.

The three integer ranges have no gap because
`floor((s-1)/2)+1 = ceil(s/2)`. All use full tangent certificates; the
generic-corank divisibility theorem is not needed to complete this result.

## 8. Exact assigned bounded-grid conclusion

Let `N = am^2`. Full span of the original three-arm tangent matrix gives a
nonzero `N`-square minor of the original polynomial Jacobian, not merely
of its rationally reduced form. Every Jacobian entry has total degree two
in the factor coordinates, so the minor has total degree at most `2N`.
It cannot vanish on the full Cartesian grid
`{0,1,...,2N}` in every factor coordinate: induction on the variables and
the univariate root bound prove this for any polynomial whose degree in
each variable is below `2N+1`.

Therefore actual integer factors with every coordinate in
`Fin(2am^2+1)` give a surjective tangent map. For every tensor `T`,
surjectivity supplies its three collections of tangent coefficients
`u,v,w` at those fixed factors, exactly in the order of quantifiers of the
assigned square parent. The usual parameter-dimension lower bound gives
the stated complex generic rank equality. No change of the prescribed
grid, target, or Jacobian is required.

## Audit limits

No geometric counterexample or missing hypothesis was found in the
short-head tail or in applying the reviewed constructions at `s >= 43`.
The distinction between ordinary one-scalar blocks, disjoint components,
and an unrestricted shared-core transfer remains essential. The latter
has not been proved by these arguments. This audit is an independent
paper review; it does not turn source finite-field checks into a general
proof and does not certify a Lean development or the whole assigned
parent.
