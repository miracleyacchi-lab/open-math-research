# Actual full rank in the PROJECTIVE_COVER width branch

**M, exact scope.** Let \(25\le a\le47,\ b\ge4a,\ c>L+b\), in the
strict H3 range, with \(L=a+b-2\), \(r=\lceil abc/(L+c)\rceil\),
\(E=ab-r\), and \(\sigma=rL-cE\). Use the residual negative layer of
PROJECTIVE_COVER: \(s=\lfloor E/L\rfloor\ge8\),
\(Y=E-sL>0,\ W=s(s-1),\ Y<L-s(s+1)\). Assume the width exit
\(Y^2+2WY\le3LW\). Then the actual \(r\)-point addition Jacobian is
surjective at some complex placement. This validates the width
exit only; the HIGHER and PROJECTIVE_RECORD exits are separate.
We use the fixed packet allocations and scalar comparisons cited
in PROJECTIVE_COVER §1 (see ALLOCATION.md), not their ability to
imply rank by themselves.

Use \(f(k)=k(L-k+1)\), \(\kappa=E-f(s)=W+Y\), and
\(\delta=f(s+1)-E=L-s(s+1)-Y\ge1\).
The high-third condition gives
\[
 \frac{E}{L}\le \frac{ab}{L+c}<\frac{a}{3+2(a-2)/b},\qquad
 b(a-3s)>2s(a-2),\qquad a\ge3s+1.
\]
In particular \(s\le15\). **Uniform second-axis room.**
In fact \(b\ge13s+3\). If \(4a\ge13s+3\), use \(b\ge4a\).
Otherwise \(a-3s<(s+3)/4\) and \(a-2\ge3s-1\), whence
\[
 b>\frac{8s(3s-1)}{s+3}>13s+3,
\]
where the numerator of the last difference is \(11s^2-50s-9>0\)
for \(s\ge8\). Thus the short private-donor branch below does not
need the older sum-of-squares block realization or a separate
exception at \(a=3s+1\).

## 1. Literal columns and the shared-edge normalization

Write \(P_i=x_i\otimes y_i\) for a pair radial, and work first in the
quotient \(V=(A\otimes B)/\langle P_i\rangle\). The actual third-factor
variations already span \(\langle P_i\rangle\otimes C\).
A group of \(s\) generic pairs on a third coordinate has annihilator
of dimension \(\kappa\) in \(V^*\): killing both own marked spans
leaves \((a-s)(b-s)\) matrix entries and the \(r-s\) other radials
give independent scalar equations. The latter assertion follows
by specializing projected pairs to coordinate products; thus its
nonempty open may be intersected with other rank opens. At a group of
\(s+1\) pairs the analogous projected tangent fills \(V\), since
\(\delta\ge1\). These dimensions refer to the actual quotient.

For two labels \(i,j\) in a source group the literal tangent
columns contain their difference
\[
 x_i\otimes y_j\otimes (z_i-z_j)
\]
using a second-arm column at \(i\) and a first-arm column at \(j\), and
similarly in the reversed orientation. Set
\(z_p=e_{\rm source}+\epsilon^2\eta^{s-p}v_p+\epsilon d_pe_{\rm target}\)
for ordered packet labels \(p=0,\ldots,s-1\). The \(d_p\) on the repeated
labels are all equal (zero for a private donor), so each crossed
difference within the packet is divisible by \(\epsilon^2\).
For \(p>p'\), divide also by \(\eta^{s-p}\); at \(\eta=0\) the column
is the directed cross tensored with \(v_p\), the designated coordinate
vector or sum for a shared unit. The two-disjoint-pair split uses
distinct leading scalar weights on blocks and a smaller parameter
inside the two pairs. The inter-block differences, divided by their
nonzero leading scalar differences, give the large piece; the
two intra-pair differences give the two units. In each construction
these are regular limits of **linear combinations of actual
columns**; they can all be adjoined at once. No count of abstract
independently assignable tangent variables is used.

Normalize one bridge joining endpoint owners with anchors
\(\alpha,\beta\). If its centre is \(h\) and leaf is \(k\), specialize
\(x_h=x_\alpha+\tau u,\ y_h=y_\beta+\tau v\).
Write \(F_P,F_Q\) for the actual dual matrices at those endpoints. They
kill, respectively, the \(\alpha\)-row and \(\beta\)-column. Hence
the two crossed tests on \(F_P+F_Q\) at \(\tau=0\) are exactly
\(F_P(x_k,y_\beta)=0\) and \(F_Q(x_\alpha,y_k)=0\).
On the endpoint radials replace the centre equation by the
normalized equation after subtracting the own-arm row or column:
it is \(F_P(u,y_\beta)+\tau F_P(u,v)=0\) and
\(F_Q(x_\alpha,v)+\tau F_Q(u,v)=0\), respectively.
For nonendpoints and private lifts keep the centre radial **unscaled**;
at zero it is the test at \((x_\alpha,y_\beta)\).
These new equations are equivalent for \(\tau\ne0\); to write
a polynomial matrix one may replace the centre row after subtracting
the corresponding owner equations before dividing. Unaffected
ordinary source cells are kept: clean matching excludes the star
and both anchor sources from ordinary inputs of either endpoint
cluster. The two endpoints receive real separate tests, not two
independent assumptions about a shared test.

After eliminating the \(s\) own rows and columns, the named ordinary
groups give distinct directed cells and their radial diagonals.
Within each group only independence of the first vectors is needed
if the second vectors of **all** its active groups are jointly
independent: pick them as part of a basis and separate the columns.
At a normalized endpoint, its anchor-partner and leaf radials,
normalized radial, and the separated shared test are distinct
entries of a rectangle using at most three first and three second
vectors. For a nonendpoint the two anchor radials, the off-diagonal
centre radial and the leaf radial also fit such a rectangle. The
relevant first and second lists remain independent at each occurrence:
first vectors need only be independent **within** each ordinary or
special group; second vectors across groups are independent by the
bounds below. Other fixed radial pairs, after projection, impose
generic scalar constraints up to the remaining dimension. For
clarity, any space of bilinear forms separates nonzero rank-one
evaluation functionals: these evaluations span its full dual
because rank-one products span the ambient matrix space. Therefore
a generic list of any length has rank the smaller of its length
and the space dimension; existence of suitable evaluations follows
by successively extending an independent list. This applies with
arbitrarily dependent ordinary row *choices*, once their displayed
cells are already independent.

## 2. The short private-donor branch \(Y<W,\ L\le2\kappa\)

Here \(J=L-Y>Y\), quotient \(1\), remainder \(Y\), with
\(J-Y\le2W\). The NEGATIVE_BEYOND allocations give at most one
private high donor per low target, and the FORTYEIGHT §1.1 bounds
give at most 12 ordinary templates, at most six if a private donor
occurs. The proof of ALLOCATION.md recalls why its normalized
geometry hypotheses apply. The \(b\ge13s+3\) bound above supplies
all second-axis room directly: without a donor at most \(12s+3\)
projected second vectors are used; with one donor at most
\(6s+(s+1)+3=7s+4\). The projected first dimension \(a-s\) suffices
for each group separately. In a donor group the forced \(2s\) crosses
use its exceptional label; ordinary donated crosses from this group
are inside the repeated set, so these distinct tests do not overlap.

The zeroth donor map is onto \(V\). For a first-order direction that
weights only its exceptional label by one, the first-order transfer
from its zeroth kernel has annihilator described exactly as follows:
there is a unique lift \(G\in V^*\) such that \(G-d_jF\) kills each
donor label's projected tangent, with \(d_j=0\) on repeated labels
and \(d_j=1\) at the exceptional label. In fact the weighted functional
on the donor direct sum factors through the surjective zeroth sum
if and only if it vanishes on that sum's kernel. The equations imply
the \(2s\) forced crosses just used. The lift equations can be
regularized in the ambient bilinear forms also at \(\tau=0\) for a
paired target; uniqueness at nonzero \(\tau\) suffices for the
rank inference from this augmented system.

Let \(N\) be the exterior-label count obtained by removing the target
labels, any private donor and ordinary sources, and the special
bridge labels and partner anchor. The bound \(r-N\le14s+4<5a\),
\(r>ab/2\), \(b\ge4a\) gives
\(N>\max(4a-6,2b+4)\). With no donor the fixed constraints leave
exactly \(N\) degrees before the \(N\) exterior radial tests.
Generic exterior pairs then kill the matrix.

With one donor the degrees before exterior tests are \(N+\delta\)
for \(F\), and at most \(N-\delta\) for the affine lift at fixed \(F\).
Indeed the residual ordinary budget gives
\(\kappa-(P+2s)=\delta\); the homogeneous lift kills the \(s+1\)
donor marks. The possible specialized centre and two anchor diagonals
are three independent cells after eliminating those donor marks
(the bridge source and both anchors are not donor labels).
Other fixed radials are generic scalar constraints after these
named cells. Because \(N>L>\delta\), no dimension clipping is needed.

On the locus satisfying all the radial conditions, \(F\ne0\) has
rank at least two: a rank-one form can vanish at at most \(a+b-2=L\)
unaffected generic pairs, since each must have at least one of its
factors in one of two hyperplanes. If \(G\) is a scalar multiple
of \(F\), at least one donor label is killed separately by \(F\);
the \(s+1\) labels then force zero, even ignoring the centre radial,
because \(\delta\ge1\). The same dimension argument shows a pure
nonzero \(G\) with \(F=0\) is impossible.

At \(N\ge4a-6\) generic exterior first marks no nonzero quadratic
form of rank at most four vanishes on all of them. The rank-four
variety has affine dimension at most \(4a-6\) (choose its support
and its internal symmetric form); after projectivizing, one
nontrivial equation per independently generic first mark excludes
it. If the two displayed evaluations \(F^\top x,G^\top x\) are
dependent at all exterior marks, all their pair minors are such
quadratics, so proportionality holds at every input. Rank at least
two for \(F\) then forces \(G\) globally proportional: compare
inputs with independent \(F\)-images and their sum, and compare
every other input with one of them; an input in \(\ker F\) is
handled by adding each of the two independent inputs. Otherwise
the evaluations are independent at every exterior label at a
generic point of any dominating positive-kernel stratum: on
the irreducible projectivized generic kernel over actual pair
parameters the ranks are uniform by exterior label permutations.
Fix all exterior first factors generic before counting the second
ones. Two independent evaluations impose two scalar equations on
each remaining second factor. After common projectivization the
relative dimension is at most
\[
    (N+\delta)+(N-\delta)-1-2N=-1.
\]
Thus there is no generic normalized kernel. This completes the
short branch using the actual two-matrix system, not an abstract
transfer rank assumption.

## 3. The single-exception and multiple-exception branches

Use the allocations of ALLOCATION.md, with no private lifts. An
owner has prescribed ordinary demand \(P_i\) and residual
\(d_i=\kappa-P_i\ge0\). A cluster of \(m\) exceptions has
\(\sum_i d_i\le mL\), with \(m=1\) in the active small-residual
clusters and \(1\le m\le3\) in the large-residual allocation.
An inactive owner has no exception and \(d_i=0\).
The third mark at exception \(j\) is
\(\sum_i\lambda_{ji}e_i\), with all coefficients and \(2\times2\)
minors nonzero (a finite generic matrix suffices). Its true
tangent restriction is the pair of evaluations of
\(\sum_i\lambda_{ji}F_i\) on that marked row and column.

For a single cluster, with \((X_j,Y_j)\) its exceptional marks, fix all
ordinary sources feeding it, its own \(s\)-label groups, its exceptions,
and the special pairs if present; leave \(N\) exterior marks.
The ALLOCATION.md bounds imply that after removing the \(s\) own
and \(m\) exceptional first vectors the remaining dimension
\(a-s-m\ge s\), and that active ordinary and special second vectors
stay jointly independent after the same projections. This check
is essential: do not project arbitrary prescribed contact planes
and assume their ranks unchanged. Here the projection is on the
actual cells of §1, with those precise group sizes. Hence the rank
of ordinary and normalized tests is unchanged after quotienting the
owner by all exception rows and columns. The \(m\) exceptional
radial constraints become automatic and the other fixed scalar
constraints retain full rank. Before the exterior tests the space
has dimension \(N+d_i\) and its subspace killing the exceptions
has dimension
\[
    N+d_i-m(L-2s-m+1).
\]
Indeed the matrix dimension drop is
\((a-s)(b-s)-(a-s-m)(b-s-m)\), minus the \(m\)
now-automatic scalar constraints. This computation is unsaturated
since \(N>mL\). Thus the actual image for an owner under all
exceptional restrictions equals the full compatible list space
\[
 \begin{split}
 p_j(U_i)&=0,\quad q_j(V_i)=0,\quad p_j(X_j)=q_j(Y_j)=0,\\
 p_j(X_\ell)&=q_\ell(Y_j)\qquad(j\ne\ell).
 \end{split}
\]
Here \(U_i,V_i\) are the two own marked spans. Its dimension is
\(m(L-2s)-m(m-1)\): the off-diagonal equalities are independent
since exception lists are independent after the two own projections.
The inclusion is imposed by actual bilinear matrix restrictions and
the dimension calculation proves equality. In particular **no extra
vanishing on the ordinary second span** needs to be imposed on \(q_j\).
The weaker image assertion with that extra condition would not alone
justify the present two-owner argument.

For any two owners \(i,i'\), the sum of these images with
coordinate-\(j\) weights \(\lambda_{ji},\lambda_{ji'}\) is onto the
\(mL\)-space of all exceptional outputs. To see this, represent
an annihilator by \(u_j\) modulo \(X_j\) and \(v_j\) modulo \(Y_j\).
Testing a single \(p_j\) vanishing on \(U_i+X_*\), or a single
\(q_j\) vanishing on \(V_i+Y_*\), forces membership in these sums,
where \(X_*,Y_*\) are the full exceptional spans. The two owner
spans are independent modulo \(X_*,Y_*\) because \(a,b\ge2s+m\)
and the disjoint owning marks are actual generically independent
lists. This leaves representatives only in \(X_*,Y_*\).
On the free off-diagonal value \(p_j(X_\ell)=q_\ell(Y_j)\)
the annihilator condition gives
\(\lambda_{ji} u_{j\ell}+\lambda_{\ell i} v_{\ell j}=0\)
for each of the two owners. The corresponding \(2\times2\) miner
is nonzero, so each pair of coefficients vanishes. For \(m=1\)
there are no off-diagonal values. This uses the same actual
placement and proves full rank on **every** support of at least
two owners, including zero ordinary demand or zero residual at
one owner. There is no three-owner rank hypothesis.

## 4. Exterior incidence for these clusters

Inactive owners are killed by their \(N\) exterior scalar tests
since \(d_i=0\). In each active cluster a singleton nonzero matrix
would kill its own \(s\) marks and at least one exception separately.
As above \(\delta\ge1\) rules this out even omitting the one
specialized radial. Every nonzero matrix has rank at least two.
At a general point of any positive-dimensional generic
kernel (projectivized), ranks of fixed sublists of evaluations
are uniform across the \(N\) exterior labels by the same
irreducibility and permutation argument as in §2. Fix the exterior
first factors generic first, and charge the exterior **second**
factors afterward.

If the evaluations of the support \(I\) are independent, the
exceptional full rank \(mL\) and \(\sum d_i\le mL\) give
relative dimension at most
\(\sum_{i\in I}(N+d_i)-mL-1-|I|N\le-1\).

Otherwise choose a common minimal dependent sublist of size
\(j\ge2\). No one evaluation vanishes identically at all exterior
first marks, since they span. The relation is unique projectively
and all its coefficients are nonzero. Discard the exceptional
sum constraints and all other matrices for the upper bound;
the \(N\) second factors still pay \((j-1)N\).

* If the coefficient ratios are constant, generic exterior first
  marks span \(A\), so one matrix is a fixed combination of the
  others. Solve for one of the remaining basis matrices on a
  second owner group as well as on its own. Its homogeneous
  freedom is at most \([N+E-f(2s)+1]_+\) by projecting off the
  two actual owner groups, discarding the centre radial if present.
  All remaining fixed radial products are generic there.
  Since \(f(2s)-E>mL+K+2\), this is at most \(N-mL-K-1\),
  where \(K\) is an upper bound on the cluster size.
  Count the other \(j-2\) basis matrices, the \(j-1\) relation
  coefficients, common projectivization, then the exterior
  equations. Using \(\sum d_i\le mL\) and \(j\le K\) gives a
  strictly negative relative dimension.
* If a ratio varies, pick that pair of matrices. By exterior
  symmetry the ratios for this pair are pairwise distinct on the
  generic rank chart. Let \(g=a-s\). The two weighted evaluations
  of their homogeneous first-form spaces, each of dimension \(g\),
  intersect in dimension at most one. Indeed two independent common
  words would give forms \(L_1,L_2,M_1,M_2\) with
  \(L_1M_2-L_2M_1=0\) on all exterior first factors, hence identically
  by the rank-four quadratic argument. Independence and factorization
  of the linear forms imply \(M_1=\mu L_1,\ M_2=\mu L_2\) for one
  nonzero scalar, forcing the ratio to coincide on at least two
  positions (a nonzero linear form vanishes on at most \(a-1\)
  generic first marks). Contradiction. Choose \(2g-1\) positions
  of full joint evaluation rank. Each individual restriction is
  injective by general position. For fixed projective relation
  coefficients on these positions, the remaining pair has homogeneous
  freedom at most \(b-2s\), since the weighted first spaces now
  intersect in dimension one and the two own second annihilators
  intersect in dimension \(b-2s\). The formula for the intersection
  of the two tensor products follows by adapted bases. Counting
  the other \(j-2\) matrices, the \((j-1)(2g-1)\) coefficients,
  common projectivization and the exterior equations gives
  \[
     -N+mL+(j-1)(2g-1)+b-2s-1<0
  \]
  from \(N>mL+2aK+b\).

Thus every cluster and paired-cluster normalized problem has zero
kernel generically. This is an actual simultaneous rank conclusion
for the selected fields and equations, including correlated
exterior evaluations.

## 5. Return to the original Jacobian

For a paired cluster use a separate *witness* specialization at
\(\tau=0\) for its normalized determinant, then some \(\tau\ne0\)
for the unnormalized determinant. For different pairs these witness
specializations need not coincide. Each resultant full rank test is
a nonempty open of the **same** irreducible original pair space.
The intersection of these finitely many opens therefore supplies
one global pair placement. In the limiting global equations the
only shared tests couple the disjoint paired endpoints; first-order
private transfers have one designated receiver and all exceptional
sums are within their clusters. The zero kernel just proved gives
full rank of the common limiting **actual** column list modulo
the radials. For the generic pair placement the radial rank is
constant during the third-mark perturbations. A full limit minor of
the divided columns is nonzero on some nonzero small parameters;
multiplying or dividing a column by a nonzero scalar does not
alter inclusion in the original tangent span. Restore the radial
arms to obtain full \(abc\)-dimensional actual span. Finally the
literal minor has integer coefficients and degree at most \(2abc\);
iterated univariate interpolation gives the required integer grid.
This concludes the width exit only.
