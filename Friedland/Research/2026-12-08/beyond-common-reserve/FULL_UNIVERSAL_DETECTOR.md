# Full actual paired detection beyond the common first reserve

2026-12-08 JST. This paper theorem integrates the independently reviewed
relation, local receiver, first-stripe and allocation results in this
continuation. It is not a Lean formalization of the geometry. The original
three tangent arms, actual shared factors and exact point budget are retained.

## 1. Statement and quantifiers

Let a=2s+1 be odd with a>=257, rho=s-1 and L=s+1. Let gamma be positive
with gamma=a (mod 4). Choose epsilon in {0,4} so that

    u=(3(a-epsilon)+gamma)/8

is an integer. Put k=(3a+gamma)/4. For gamma>=rho-1, use u independent first rows at both
special diagonal long pairs. If epsilon=4, add two independent E/E rows
y1,y2 and their sum at star/star. There are exactly 2u+3epsilon/4=k
mixed points. Their first-row spans satisfy

    H0=H1, dim H1=u                         (epsilon=0);
    H0 subset H1, dim H0=u+1, dim H1=u+2    (epsilon=4).

Let W=ann(H1), W0=ann(H0), and delta=(5a-gamma-epsilon)/8. Then
dim W=delta and dim W0=delta+epsilon/4. For this high-surplus construction,
let K be the entire actual core conormal at the paired tuple, with both
long core dimensions h=s+1. For gamma<=rho-2, use the inherited full
nu3 theorem's suitable mixed tuple and its entire core conormal instead;
no assertion transfers its property to an arbitrary special paired tuple.

**Full detector theorem.** If

    45gamma <=29a-464,       11gamma <=7a-epsilon,                 (1)

there exists a suitable mixed tuple whose entire core conormal K has
the following property: every gamma-plane F in K admits an actual width-two head whose homogeneous
strip map is injective and whose residual map is injective on F. There
are exactly 3a homogeneous strip columns and 4k=3a+gamma mixed rows.
The head may depend on F. All source, radial and mixed terms use the
same actual factors. This property transfers to a nonempty open of
unrestricted mixed tuples and supplies exact-budget stacking. For
gamma>=rho-1 the paired tuple above supplies this witness; for smaller
gamma the inherited full nu3 tuple supplies it.

**Three-fifths corollary.** Every positive gamma=a (mod 4) with
5gamma<=3a is covered. Indeed 45gamma<=27a<=29a-464 for a>=257, and
11gamma<=33a/5<=7a-epsilon. There is no gap at gamma=delta or delta-1.

## 2. The closed bad locus and its complete fixed-plane list

The inherited full nu3 theorem already proves the claim for gamma<=rho-2.
For the fixed-plane argument in this and subsequent sections, assume
gamma>=rho-1 and use the paired tuple of Section 1.

At a special long pair e, the sum of the actual mixed tangent spaces
depends only on the first-row span He:

    A tensor b_e tensor c_e
      + He tensor B tensor c_e + He tensor b_e tensor C.         (2)

This identity holds in the full long spaces, including the new head
directions. Changing row bases preserves both the entire mixed tangent
space and the number dim H0+dim H1=k of actual points. It is legitimate
to transport by the stabilizer of H0,H1 without fixing each row.

For this argument use the actual common-long-line head family of the
constructions: mixed points at the same special core pair share their
extended long factors. This family is preserved by the row-span changes
in (2) and by the indicated coordinate actions. Detection by a fixed
admissible head is open in F. Its union over this family is open, so
planes undetected by the family form a closed subset of the projective
Grassmannian Gr(gamma,K). Detection by this family implies detection by
the full actual head family. The closed subset is invariant under the connected
triangular group of the first flag W inside W0 and the two long triangular
groups on the reserved coordinates, with special-to-reserved unipotents.
The inherited Borel fixed-point argument reduces emptiness to detection
of every fixed plane.

The exact sector table is proved in
`first_stripes/FIRST_STRIPE_CLASSIFICATION_AND_RECEIVERS.md`.
Reserved-reserved sectors allow A*, star-reserved sectors W0,
E-reserved and cross-special sectors W, and the special diagonal
sectors are zero. Under (1), gamma<a-2=2rho+1 and gamma<2delta+1.
The torus characters are distinct and fixed planes are coordinate
lower ideals. Their complete list is:

* Inside-W reserved lower ideals, possibly with one or two long-special
  cells at the first first-coordinate level and least opposite reserved
  coordinate. Two special directions on different long axes would force
  2rho+1 cells; a cross-special cell forces at least (rho+1)^2.
* When gamma>delta, first-direction stripes containing the full W-column
  at the least reserved long cell, then a nonempty first-coordinate
  prefix outside W there. All remaining cells are reserved and inside W.
  If epsilon=4, the first extra direction is W0/W, so all W0 occurs.

An outside-W cell at a second reserved long coordinate forces at least
2(delta+1)>gamma cells. An outside-W star-reserved cell forces
(delta+1)(rho+1)>gamma. These counts also exclude all outside-W cells
when gamma<=delta. Thus the list includes both boundary cases.

## 3. Small surpluses and large projections

If gamma<=rho-2, use the inherited full nu3 theorem and unrestricted-core
openness, with its unchanged actual-factor quantifiers. Assume henceforth
gamma>=rho-1. Let j be the reserved long projection size and ell the
number of first levels of an inside-W plane. For j>=rho-1,

    ell<=gamma-j+1<=gamma-rho+2.

Theorem 1 of `relations/SHARP_RELATION_STRATA.md` applies under (1).
Its saturated polynomial relation-space classification and rank-one
quotient-line count detect the whole plane, including both possible
long-special corrections. The actual interpolation remainder and mixed
corrections are retained. For epsilon=4 its ell first covectors fit on
the main a-4 nodes and avoid the perfect padding, by that theorem's
transversality and reserve bounds. It does not require gamma independent
first covectors. This handles every large projection and long-special
stripe, also when gamma>delta.

## 4. Small projections: all integer remainder cases

Suppose j<=rho-2. There are no long-special cells. The inherited Ferrers
labeling gives distinct projection exponents n_j>=n0=L+2, without
interpolation overflow. Each actual source is a nonzero scalar multiple
of D^(n_j) alpha_i, with the same alpha_i at every cell of first index i.
The least long cell belongs to every nonempty first row, so all rows
have common least exponent n0. Mixed source corrections vanish because
the actual reserved long covectors vanish on both special lines.

Set B=(a-gamma)/4 and d=gamma-delta=(9gamma-5a+epsilon)/8. These are
integers; the second inequality of (1) is precisely d<=B.

### Epsilon=0, d<=0

Here B<=gamma<=5B and gamma=B (mod 2); the lower bound follows from
gamma>=rho-1. Decompose gamma as a sum of B capacities in {1,3,5},
and use the inherited 5/7/9-slice paired receivers. They admit every
local pattern of their capacity. Their dimensions sum to a and their
point counts to k. The inherited hierarchical scaling determinant
detects the plane, with ell<=gamma<=delta independent first covectors.

### Epsilon=4, d<=-2

This is precisely 9gamma<=5a-20. Apply the same 5/7/9 construction on
n=a-4 main nodes and add the inherited perfect four-block. The main
reserve has dimension delta-2>=gamma, so all chosen first covectors
avoid the padding. This is the proved component-cap construction;
the perfect block receives zero residual capacity.

### Epsilon=4, d=-1 or d=0

The coupled eight-slice receiver in
`relations/EIGHT_LOCAL_COLUMN_THEOREM.md` has seven mixed marks,
four output dimensions and a four-dimensional common reserve.
It detects every pattern of four cells, including four equal exponents
at different first indices. Its repeated-index proof uses the same
alpha_i, explicit quotient functionals and a four-term polynomial
positive-root count.

| d | blocks | first dimension | output dimension | common reserve |
|---:|---|---:|---:|---:|
| 0 | one eight, B-1 nines | 9B-1=a | 5B-1=gamma | gamma=delta |
| -1 | one eight, one seven, B-2 nines | 9B-3=a | 5B-3=gamma | gamma+1=delta |

Counts are nonnegative for a>=257. All local patterns are allowed,
so the inherited hierarchical scaling proof applies without a forbidden
assignment. The exceptional H0 inside H1 flag and exactly k points
are preserved.

### Either epsilon, d>=1

Since d<=B, use:

| epsilon | nine-slice | eleven-slice | coupled ten-slice |
|---|---:|---:|---:|
| 0 | B-d | d | 0 |
| 4 | B-d | d-1 | 1 |

Their output/common-reserve dimensions are (5,5), (7,6), (6,5).
The sums are gamma outputs, delta=gamma-d reserve directions, a first
coordinates and k mixed points. The coupled ten-block preserves H0,H1.
The local theorems in `relations/ELEVEN_LOCAL_COLUMN_THEOREM.md`
and `controls/TEN_LOCAL_COLUMN_THEOREM.md` allow every repetition
pattern except a full-capacity collection of equal exponents. The
eleven-block needs L>=16, weaker than the present L>=129.

The ordered allocation theorem in `relations/GLOBAL_ORDERED_ALLOCATION.md`
places the six-capacity deficit bin first, then seven-capacity deficit
bins, then ordinary five-capacity bins. It removes descending prefixes
from first rows, ensuring at least two exponents in each deficit bin.
Its invariant is: remaining first-row count <= remaining capacity minus
remaining deficit-bin count. Initially this is ell<=delta=gamma-d.

At a step with N cells, d deficit bins and next capacity c, put N'=N-c.
Then N'>=c(d-1). At most t=max(0,ell-(N'-d+1))<=c-1 rows need to
be emptied. The t shortest rows have total length <=tN/ell<=c.
Empty those rows. If t>0 and all emptied rows were singletons, their
label is n0 and t<c; take one front cell from a remaining nonsingleton
row, whose label is greater than n0. If t=0, take two front cells from
one nonsingleton row instead. Fill the remaining capacity by legal
prefix removal. The common least exponent persists in every nonempty
row, so the invariant and nonmonochromatic condition induct.

Independent variables z_ig multiplying first vector i's block-g
component fix, by determinant multidegree, the count assigned from
each row to each block. Scaling block nodes by R_g then makes the
lexicographic leading R_g exponent select exactly those descending
prefixes. Exponents within a row are distinct, so this allocation
is unique. Its coefficient is a product of nonzero allowed local
minors. This proves a nonzero joint determinant and excludes the
cancellation gap in a merely combinatorial assignment.

Intersect with the nonempty open requiring ell independent first
covectors in the global reserve. Positive block scales with globally
distinct nodes and squares can also be chosen. The actual head thus
detects the whole plane. All small-projection cases are covered.

## 5. The first-direction stripes outside W

These have gamma>delta. Their complete detector theorem is proved in
`first_stripes/FIRST_STRIPE_CLASSIFICATION_AND_RECEIVERS.md` under
gamma<min(2delta+1,2rho+1) and 11gamma<=7a-epsilon, already established.
The least monomial injects the full W-column, or W0-column if epsilon=4.
The 9/11/10 assembly leaves one quotient line on each usable eleven-block;
every other exponent maps onto it. Scaling detects all additional
reserved cells. Surjectivity from the full first-coordinate space fills
the remaining outside-W directions. Adapted flags transport the whole
plane by the stabilizer of H0,H1 from (2).

The coupled ten-block maps its six-dimensional W0 isomorphically to
its residual space and therefore detects the required W0/W direction.
A split perfect four-block would annihilate its padding-supported
source and cannot replace this step. The proof covers all additional
reserved cells, not only the single-long-cell part of a first stripe.

## 6. Completion, unrestricted openness and exact endpoint

Every fixed plane in Section 2 is detected. A nonempty invariant closed
bad locus would have a Borel fixed point, contradiction. This proves
forall gamma-plane F exists actual head, in the full core conormal.
The inherited proper relative-Grassmannian openness theorem transfers
this to unrestricted mixed tuples, allowing core-kernel jumps in its
raw-matrix formulation. Expected core rank can be imposed on the same
open: k<a and k-1<=(h-1)^2 hold for a>=257 and gamma<a.

In terms of k, the first bound of (1) is k<=floor((41a-116)/45).
Since epsilon=4(k mod 2), the second is 11k+(k mod 2)<=10a, equivalent
to k<=floor(10a/11): for odd k the even right side is already at least
11k+1. The exact endpoint proved by these constructions is therefore

    K3_plus=min(floor((41a-116)/45),floor(10a/11)),
    G3_plus=4K3_plus-3a.                                        (3)

Every positive admissible gamma<=G3_plus is covered. Formula (3)
is a sufficient construction endpoint, not a nonexistence assertion.
The full three-fifths cap follows, and G3_plus is positive for a>=257.

`FULL_THREE_FIFTHS_TAIL.md` derives the exact critical tail, all ceiling
carries and the original bounded-factor quantifiers. Its both-parity
leading coefficient is 5/6. The stronger endpoint (3) also makes the
earlier nu1 threshold sufficient for both parities for every odd a>=277.
The assigned full target still contains the unbounded smaller-width
range, which this tail theorem does not resolve.

## 7. Verification boundary and provenance

Each new component has an independent paper audit and exact executable
controls. Finite samples check identities and transcription; they do
not replace the quantified argument. A separate final-hash audit covers
this integration. The preceding frozen proofs remain unchanged.

Inherited actual reduction, safe monomial response, 5/7/9 receivers and
unrestricted openness come from the cited files in
`../linear-surplus-and-attainable-kernel-jets/` at its pinned research
commit. The previous full theorem and its audit are in
`../ci-stability-and-universal-detectors/`. A manifest records exact
source versions and hashes.

The merged Lean CI verifies active research modules including the
sparse-root norm lemma. It does not formalize the Borel reduction,
actual heads, new local column theorems, allocation theorem or this
full universal geometric theorem.
