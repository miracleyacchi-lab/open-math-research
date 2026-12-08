# Full actual paired nu3 detectors beyond the half-axis cap

2026-12-08 JST. Characteristic zero. This note proves a uniform geometric
statement from the previously saved actual equations; it is not Lean
verified. The complete assigned Friedland parent remains open. All pairings
are algebraic bilinear, without complex conjugation.

## 1. Statement and exact inherited inputs

Let `a=2s+1>=257`, `rho=s-1`, `h=s+1`, and `L=s+1`. If

    gamma > 0, gamma = a (mod 4), 9 gamma <= 5a-128,                 (1)

then the full actual nu3 width-two head family has universal detection of
every gamma-plane at a suitable common mixed core tuple. Precisely, the
number of mixed points is `k=(3a+gamma)/4`, the homogeneous strip map has
`3a` columns and is injective, and each gamma-plane in the entire actual
core conormal admits an actual head whose residual map is injective on
that plane. The head may depend on the plane. The property transfers to
a nonempty open of unrestricted actual mixed core tuples, and this open
intersects the expected-core-rank open.

For `gamma<=rho-2=s-3`, this is the inherited full nu3 detector theorem
followed by the inherited unrestricted-core openness theorem. The new
argument below treats

    rho-1 <= gamma <= (5a-128)/9.                                  (2)

All inherited files cited here are at research commit
`1096ebd664365e0c77b14f076aded0253c16a6c5`:

* `Friedland/Research/2026-12-08/linear-surplus-and-attainable-kernel-jets/nu3/NONZERO_TAIL_PAIRED_REDUCTION.md`
  (exact actual radial and mixed equations, fixed-plane classification);
* the same directory's `GEOMETRIC_PAIRED_SCALAR_RECEIVERS.md`
  (uniform 5/7/9 receivers, perfect four-slice block, actual monomial inputs);
* `.../ferrers/LINEAR_SURPLUS_UNIVERSAL_DETECTORS.md`, Lemmas 2.1, 2.2,
  3.1 and Section 4 (exact full response and generic bases after coordinate
  deletion);
* `.../ferrers/sources/OPENNESS_TRANSFER.md`
  (fixed-ambient universal detection, unrestricted expected core, stacking);
* `Friedland/Research/2026-12-08/efficient-shared-marks-coefficient-one-tail/core/EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md`,
  Sections 3 and 5 (adaptive Ferrers labels and the previous low-gamma theorem).

The SHA-256 values are in `SOURCE_MANIFEST.json`. No previously saved file
is copied or changed by this note.

## 2. Exact actual model, including the stripe corrections

The pure tails, nodes, and exact radial functional are those of the first
inherited input. Put `D=diag(t_i)`. After the full radial system is reduced,
write its four special vectors as `(p0,p1,q0,q1)`. They satisfy

    p0 + D^L p1 - D^3 q0 - D^2 q1 = -g(F),                         (3)

where `g(F)` is the actual divided-difference interpolation remainder.
It is not replaced by a no-overflow monomial expression.

A paired mixed first row `x` occurs at both `(x,e0,e0)` and `(x,e1,e1)`.
For a reserved core form the eight column vectors annihilated by the mixed
row are

    p0, Dp0, p1, Dp1, q0, D^2q0, q1, D^2q1.                     (4)

A fixed stripe plane may add `z=1` or `2` cells of the form
`alpha0 tensor e_e^* tensor chi0`, with coefficients `lambda_e`.
Here `chi0` is reserved, and its actual pure tail is `c(t)=t^3 C0(t)`
for a polynomial `C0` of degree at most `rho-1`. The exact core-tail
corrections give instead

    p0, Dp0, p1, Dp1,
    q0, D^2q0 + b lambda_0, q1, D^2q1 + b lambda_1,
    b = diag(c(t_i)) alpha0.                                      (5)

An absent special cell means its lambda is zero. The other mixed correction
vanishes because the C covector is reserved. Equation (3) still uses the
full exact `g(F)`, including the special terms. In particular neither a
low-degree formula for `g_special` nor a cancellation of the correction
in (5) is assumed. This is why arbitrary generic reserved bases remain
allowed in the stripe argument.

The construction and proof for a C-special stripe are obtained by swapping
the two long factors in the entire actual head. The diagonal mixed long
pairs are unchanged by this swap.

## 3. One common mixed tuple and the four-slice parity adjustment

Choose `epsilon` equal to 0 or 4 so that

    n=a-epsilon, u=(3n+gamma)/8

is an integer. This is possible since `gamma=a (mod 4)`. Use `u`
independent paired first rows on an `n`-dimensional first block.
If `epsilon=4`, add the inherited perfect four-slice block: two E/E
rows supported on separate pairs of these four coordinates and a star/star
row equal to their sum. Its homogeneous map is injective and its surplus
is zero. The total mixed point count is

    2u + 3 epsilon/4 = (3a+gamma)/4.                               (6)

The common first reserve has dimension

    delta = a-u-epsilon/2 = (5a-gamma-epsilon)/8 >= gamma.           (7)

All witnesses below use precisely this orbit of mixed tuples: `u`
independent paired rows, together with this one specified perfect block
when needed. A change of the actual first basis transports the rows and
any independent chosen annihilator covectors to one fixed tuple and one
fixed reserve flag. The same two long lines are used in every witness.
Different arrangements with extra perfect blocks are not silently combined.

The connected triangular stabilizer of this tuple acts as in the inherited
fixed-plane classification. A fixed plane of dimension `gamma<=delta`
lies in the common first reserve. Since `gamma<2rho+1`, up to swapping the
long factors, its cells form a reserved lower ideal plus zero, one, or two
special cells `(0,e0,0),(0,e1,0)`. A special cell forces the complete
rho-cell reserved B row at first index zero and C index zero.

Write `z` for the number of special cells, `J` for the reserved projection,
`j=|J|`, `E=gamma-z-j`, and `ell` for the number of nonempty first levels.
Then

    ell <= E+1;
    j >= rho-1 implies ell <= gamma-rho+2.                         (8)

There are no special cells in the small-projection case `j<=rho-2`.

## 4. Sparse nodes and simultaneous actual input independence

For the large-projection case use all roots of

    Q_a(T)=T^a+T-1.                                                (9)

They are nonzero, distinct, and have distinct squares, as proved in the
inherited overflow calculation. They satisfy the useful identity

    t_i^(2L)=t_i(1-t_i), since 2L=a+1.                             (10)

If epsilon is four, select four roots on which evaluation of
`1,T^2,T^3,T^4` is invertible. Such a choice exists: these polynomials are
independent and have degree less than `a`, so their evaluations on all
roots have rank four. Any partition of these four roots into two pairs
also gives the required two-by-two E blocks, because values and squares
are distinct. Thus the perfect padding block really is admissible at
these sparse nodes. The remaining n roots form the main block.

For reserved inputs the actual radial response is `D^3` times the
inherited scalar response R. Its Segre base consists exactly of
`B` even of degree at most `rho-2` and `C` constant. Consequently the
inherited generic-basis theorem gives a nonempty open of ordered B,C
reserved bases whose `j` response columns remain independent after any
`epsilon+E` coordinate deletions, provided

    gamma-z+epsilon <= c_rho,
    c_rho=2rho-floor(rho/2)-1.                                    (11)

This inequality follows from (1), `a>=257` and `epsilon<=4`.
Multiplication by nonzero `D^3` preserves all deletion ranks.

Set alpha0 equal to one on the main block and zero on the padding.
For each higher first level choose disjoint subsets of main coordinates,
with sizes equal to the numbers of cells at that level, such that its
response columns restrict independently. This is possible successively
by the deletion property. Take the corresponding alpha_i to be the
indicator functions of these subsets. Deleting their total E coordinates
keeps the entire level-zero response independent. Therefore the actual
map

    g_reserved : reserved coefficient space -> C^n                (12)

is injective and its image has dimension `gamma-z`. This proves that
injectivity is a nonempty open in the product of the two reserved basis
spaces and the first covectors with alpha0 fixed as above.

In the same irreducible parameter space impose

    dim U=ell, U intersect DU=U intersect D^2U=0,
    U=span(alpha0,...,alpha_(ell-1)),                               (13)

and, for a stripe,

    b not in U+D^2U.                                              (14)

These conditions also form a nonempty open. A separate witness uses on
the main roots `alpha_i=t^(3i)` and chooses `C0(T)=T`, so `b=t^4`.
All relevant exponents in U, DU, D^2U are distinct in the required pairs;
4 occurs in neither U nor D^2U. Their degrees are below n because
`3ell-1<n`, which follows from (1), (2), (8), and `a>=257`.
For ell=1 use the maximum of `3ell-1` and 4, still less than n.
The chosen C0 extends to an ordered basis. Thus (13)-(14) hold at this
separate witness. Intersecting the nonempty opens establishes (12)-(14)
simultaneously. The argument does NOT fix C0=T while claiming the generic
response deletion theorem remains automatic.

Fix such actual bases and covectors for the rest of the large-projection
argument. X will range over the matrices with u rows in `U^perp`.

## 5. Polynomial relation spaces and a uniform exceptional-node bound

For a nonzero candidate `(p0,p1,q0,q1,F)` satisfying (3), let r be the
rank modulo U of the eight actual columns (4) or (5). If 1<=r<=7, let
`S` be their relation space, of dimension `k0=8-r`. On a Grassmannian
chart, choose a basis of S. Its evaluation matrix `A_S(t)` has k0 rows
and four columns, with each row in

    V = (C[T]_{<=1})^2 direct_sum span(1,T^2)^2.                   (15)

The row relation modulo U introduces `k0 ell` scalar coefficients.
At each main node it is an inhomogeneous equation for the four entries
of p and q, with coefficient matrix A_S(t). Stripe lambdas enter only
its right side. The Grassmannian has dimension `k0 r`.

Let q be the rank of A_S over C(T). Evaluating an element of V at two
generic distinct nonopposite points is injective. The image of S under
the two evaluations has dimension at most 2q. Hence

    k0 <= 2q.                                                     (16)

Choose a nonzero q-square minor Delta of A_S. Its degree is at most

    d_1=2, d_2=4, d_3=5, d_4=6.                                  (17)

The sum over the n main nodes of `q-rank A_S(t_i)` is at most d_q.
Indeed a rank drop by j forces any q-square minor to vanish to order at
least j. Summing these multiplicities at distinct roots bounds the sum
by deg Delta. This is stronger than merely counting exceptional nodes.

The radial row is

    w(t)=(1,t^L,-t^3,-t^2).                                      (18)

Suppose w is outside the rational row span of A_S. Then q<=3 and some
(q+1)-square augmented minor is a nonzero polynomial

    t^L A(t)+B(t), deg A<=d_q, deg B<=d_q+3.                       (19)

At a sparse node where this minor vanishes, (10) implies

    B(t)^2-t(1-t)A(t)^2=0.                                       (20)

The polynomial in (20) is nonzero. Otherwise, for nonzero A and B,
`t(1-t)=(B/A)^2` would be a square in C(T), contradicted by its odd
valuation at zero; the cases A=0 or B=0 are immediate. Its degree is
at most `2d_q+6`. Thus the augmented minor vanishes at at most that
many main nodes, independently of a and L. Combining this count with
(17) bounds the sum of augmented rank deficiencies from q+1 by

    c_q=3d_q+6, namely c_1=12, c_2=18, c_3=21.                   (21)

This sparse-root squaring step is essential: the degree L of (19) by
itself would lose a linear number of nodes.

## 6. The radial-contained exceptional strata

If q<=2 and L>=8, w cannot belong to the rational row span. To see this,
expand the augmented minors with w. Their t^L part and their remaining
part have disjoint degree ranges, so vanishing forces both e_2 and
`v=(1,0,-t^3,-t^2)` into that row span. For q=1 this is impossible.
For q=2 the row span must be their span. Every row of S then has form
`(f,g,-t^3 f,-t^2 f)`. Since f has degree at most one and its third
component has degree at most two, f must be zero. The rows span only
the e_2 line, a contradiction. (Here e_2 denotes the second column.)

If q=3 and k0=6, containment is also impossible. Choose a nonzero rational
normal `z=(z0,z1,z2,z3)` to the row span. The linear map from the
8-dimensional space V to C(T) given by dotting with z has a kernel
containing the six-dimensional S. Hence

    dim_C span(z0,tz0,z1,tz1,z2,t^2z2,z3,t^2z3) <= 2.              (22)

If an A component x=z0 or z1 is nonzero, the span is exactly
`x span(1,t)`. Any B component y would then have both y/x and
`t^2 y/x` in span(1,t), forcing y=0. The other A component is a constant
multiple of x. Thus z is a rational multiple of `(c0,c1,0,0)`, which
has nonzero dot product with w. If both A components vanish, the same
argument in span(1,t^2) shows z is a rational multiple of
`(0,0,c2,c3)`, again with nonzero dot product with w. Contradiction.

Therefore the only contained cases needed below are q=3 with k0<=5,
or q=4. No independence assumption about the radial row is made there.

## 7. Complete incidence dimension estimates

For a fixed candidate, requiring every row of X to annihilate the eight
actual columns imposes `u r` independent scalar conditions in the affine
space of X with rows in U^perp.

If q<=3 and the radial row is independent, count the gamma core
coefficients, the k0 ell relation coefficients, the k0 r Grassmannian
parameters, and the remaining nodewise p,q variables. Equations (17)-(21)
give the following upper bound on the AFFINE candidate dimension:

    (3-q)n + gamma + k0 ell + k0 r + c_q.                         (23)

The same formula holds for a stripe: its z lambdas are already among the
gamma core coefficients, and all their actual corrections are on the
right sides of the relation equations.

For a contained q=3 case, or for q=4, ignore the radial equation while
counting p,q solutions of the relation equations. Add only the z stripe
lambdas. This gives

    (4-q)n + k0 ell + k0 r + d_q + z.                             (24)

There is no omitted gamma-dimensional freedom here. By (12), the radial
equation determines every reserved source coefficient uniquely from the
p,q vectors and the z lambdas. Projection of the full candidate set to
those variables is injective. This justifies (24), even at exceptional
nodes; no reconstruction only on generic nodes is being used.

For a>=257, gamma under (1)-(2), and z<=2, (23)-(24) are bounded by the
following simple table. Larger q only improves the relevant bound.

| k0=8-r | affine dimension bound |
|---:|---|
|1|2n+gamma+ell+19|
|2|2n+gamma+2ell+24|
|3|n+gamma+3ell+33|
|4|n+gamma+4ell+34|
|5|n+5ell+22|
|6|gamma+6ell+33|
|7|7ell+15|

For k0=5, `n+5ell+22` dominates the independent q=3 bound because
`n-gamma>=14` in this range. The q=3,k0=6 contained case has already
been excluded.

Each bound is at most `u r`. For an explicit check, after multiplying
the difference by eight and using (8), the respective lower bounds are

    9a-9gamma-5epsilon-180,
    2(5a-9gamma-epsilon-124),
    19a-27gamma-7epsilon-348,
    4(5a-9gamma-epsilon-96),
    21a-37gamma-epsilon-316,
    6(5a-9gamma-epsilon-72),
    31a-55gamma-3epsilon-316.                                      (25)

All are nonnegative under (1), a>=257 and epsilon<=4. For example the
second is nonnegative since `5a-9gamma>=128`; the other expressions
are immediate after substituting `9gamma<=5a-128`. Equality is harmless:
the unknown system is homogeneous, so projectivizing nonzero candidates
subtracts one dimension. Its incidence with X consequently has dimension
strictly smaller than the X parameter space.

The two omitted ranks are handled exactly. If r=8, solving (3) leaves
an affine space of dimension `3n+gamma=8u`; projectivization again makes
the incidence bound strict. If r=0, (13) forces p0=p1=0. For a reserved
plane it also forces q0=q1=0. For a stripe, q_e lies in U and
`D^2 q_e+b lambda_e` lies in U; (14) first forces each lambda_e=0,
then (13) forces q_e=0. Finally (3) and (12) force the reserved form to
be zero. Thus there is no nonzero rank-zero candidate.

There are finitely many rank and q strata and Grassmannian charts.
The bad incidence projections therefore do not fill the X parameter
space. The desired augmented full-rank condition is open, so a generic
X makes the actual homogeneous map injective and detects the entire
chosen gamma-plane. X can simultaneously have row rank u: its row
ambient U^perp has dimension at least u because `n-u>=gamma>=ell`.
This completes every large-projection reserved plane and every stripe.

## 8. Small projections at the same mixed-tuple orbit

Suppose `j=|J|<=rho-2=s-3`. There are no special cells. Use the inherited
Ferrers assignment: if row lengths are lambda_j and their cumulative
starts are e_j, give B_j tail `T^(s+1+e_j)` and C_l tail `T^(4+l)`.
The labels e_j+l run distinctly through 0,...,j-1. The ACTUAL radial
inputs are nonzero multiples of

    D^(L+2+e_j+l) alpha_i.                                        (26)

The needed divided-difference degree bound holds because j<=s-3.
No formula (26) is applied in the high-projection argument.

Set `B=(n-gamma)/4`. It is an integer. In range (2),

    B <= gamma <= 5B, gamma = B (mod 2).                          (27)

The parity follows from `3n+gamma=0 (mod 8)`; the inequalities follow
from (1)-(2). Thus gamma is a sum of B numbers from {1,3,5}: start with
B ones and distribute the even excess, at most four per entry.
Use the corresponding inherited 5/7/9-slice paired receiver blocks.
Their slice counts sum to `4B+gamma=n`; their first rows are independent;
their surplus is gamma. There are no additional perfect padding blocks.
Use the one epsilon block already specified in Section 3 if needed.

The inherited local simultaneous-column theorem and hierarchical node
scaling detect the gamma cells in (26), with arbitrary repetitions of
the first index. The first covectors can be independent because the
common first reserve has dimension at least gamma. Transport to the
fixed mixed tuple from Section 3. Thus the small-projection and
large-projection witnesses concern the same tuple and reserve flag.

## 9. Universal detection and unrestricted core

Every fixed gamma-plane has now been detected at one common mixed tuple.
The locus of planes missed by every admissible actual head is closed and
invariant in the projective Grassmannian of the entire core conormal.
The inherited Borel fixed-point argument therefore makes that locus
empty. This step concerns the entire core conormal, not only its reserved
sector. Its dimension is at least gamma: the common reserve already
contains a reserved tensor space of dimension delta*rho^2.

Apply the inherited fixed-ambient proper-Grassmannian openness theorem.
Universal detection persists on a nonempty open of the unrestricted
mixed-tuple parameter space. Here `k=(3a+gamma)/4<=a` and
`k-1<=(h-1)^2`, so the inherited expected-core calculation applies:

    dim K_core = a h^2 - k(a+2h-2).

Intersect the two nonempty opens. The usual actual width-two stacking and
cross-head reconstruction now apply at the exact critical point budget.
The resulting critical-width arithmetic is recorded separately by the
parent research note. This proves (1) without claiming that all widths
or the assigned parent have been solved.

## 10. Verification and limitations

`verify_full_cap.py` checks the exact integer inequalities, congruences,
padding, and block decompositions over a stated finite range, and checks
symbolic relation-space identities. `literal_stripe_controls.py` rebuilds
finite actual radial/mixed systems with nonzero stripe corrections and
checks the predicted homogeneous and augmented ranks. These are controls
for the proof and signs; the uniform theorem is proved by the dimension,
polynomial, fixed-point and actual-factor arguments above.

The geometric result has not been formalized in Lean. Its new ingredient
is a bounded exceptional-node incidence argument using (10), together
with explicit treatment of the radial-contained strata and both genuine
stripe corrections. It does not claim historical priority over all
external literature.
