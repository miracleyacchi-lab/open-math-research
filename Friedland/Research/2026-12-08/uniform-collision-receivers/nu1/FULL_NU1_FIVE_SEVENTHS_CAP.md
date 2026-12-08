# Full actual nu1 detection up to five sevenths

2026-12-08 JST. All vector spaces are over C, with algebraic bilinear
annihilators. This paper continues the pinned actual width-two model.
The geometry is not Lean formalized. It proves a universal detector
component, not the entire assigned Friedland square parent.

## 1. Statement and precise tuple quantifiers

Let

    a=2s+1>=97,   rho=s-1=(a-3)/2,   h=s,
    gamma=4k-a>0,   delta=a-k=(3a-gamma)/4.                     (1)

Thus gamma is an integer congruent to -a modulo four. A mixed star
tuple consists of k independent first factors x_mu and the common
long factors b_star,c_star. Let M be the span of its first factors,
W=ann(M), and K its entire actual core conormal.

**Full detector theorem.** If

    7gamma<=5a,                                                (2)

then every gamma-plane in K admits an actual pure width-two head with
injective homogeneous strip map and injective residual map on that
plane. There are exactly a homogeneous strip columns and 4k=a+gamma
mixed rows. The head may depend on the plane. All occurrences of a
factor in the radial and mixed equations are the same actual factor.

The statement holds at one fixed mixed star tuple, and hence at any
ordered independent mixed star tuple by first-coordinate transport.
The inherited proper relative-Grassmannian argument transfers it to
a nonempty open of unrestricted mixed tuples, intersecting the
expected-core-rank open. Smaller subspaces of dimension at most gamma
are covered by extension to a gamma-plane.

The exact largest cap proved by (2) is

    K1_new=floor(3a/7),   G1_new=4 floor(3a/7)-a.               (3)

Every smaller positive admissible gamma is included. This is a
sufficient construction endpoint, not a nonexistence result beyond it.

For 5gamma<=3a the inherited full nu1 theorem already proves the
statement at the same kind of fixed star tuple. The new constructions
below are needed when gamma>delta, equivalently 5gamma>3a. No generic
open is specialized backwards to an unproved special tuple.

## 2. Actual equations and the source spaces used in the proof

Let D=diag(t_i), where the nodes are distinct, nonzero, and have distinct
squares. In the actual nu1 radial specialization, after the other strip
variables have been eliminated, the homogeneous map is

    H_X=[XD^3; XD^4; X; XD^2],                                 (4)

with X the k-by-a matrix of mixed first rows. For reserved-reserved
sources its augmented equations are

    XD^3v=XD^4v=X(v+P)=XD^2(v+P)=0.                            (5)

Here P is the literal scalar response of the source tensor. Its two
mixed core-tail corrections vanish because both reserved covectors
annihilate the star marks. This does not require their first covector
to lie in W.

For a B-star stripe, the exact special source with least opposite
reserved tail T^4 is

    (0,0,-XD^2 alpha0,0)^T.                                   (6)

Its last component is zero because the radial inhomogeneity cancels
the actual mixed correction. It is not obtained by deleting that
correction. With special coefficient lambda and ordinary response P,
the four columns whose X-images must vanish are

    p, Dp, q, D^2q+b lambda,
    p=D^3v, q=v+P-lambda D^2 alpha0, b=D^4 alpha0.              (7)

For a reserved-only plane set lambda=0 and use the same notation.
In both cases P is taken from an injectively constructed linear source
space F0. Its dimension is gamma in the reserved case and gamma-1
in the stripe case. Thus the total source dimension is exactly gamma.
Given p,q,lambda, the source P is uniquely recovered as

    P=q-D^(-3)p+lambda D^2 alpha0.                             (8)

Once the scalar-response map on F0 is injective, (8) also recovers
the underlying ordinary source tensor. This uniqueness is used in
the rank-one and rank-two counts below.

## 3. A sharper common quotient-line lemma

Let U be an ell-plane in C^a, D diagonal with simple spectrum, and
assume `U intersect DU=0`. Write pi:C^a->C^a/U. The family of lines
T such that `pi(p),pi(Dp)` span a nonzero subspace of T, for some p,
has dimension at most ell.

Indeed, if pi(p)!=0, there is a scalar d with

    (D-dI)p in U.                                              (9)

For d outside the finite spectrum, the projective p-fiber has
dimension ell-1; allowing d adds one. At a spectral value, the kernel
of D-dI has dimension one, so its projective preimage of U has
dimension at most ell. The image in P(C^a/U) cannot have larger
dimension. If pi(p)=0 but pi(Dp)!=0, the line belongs to P(pi(DU)),
of dimension at most ell-1.

The use of the actual p in (9) is essential to the sharper count.
Choosing an unrelated lift of T and then allowing U+DU would give
an unnecessary factor of two in ell.

Suppose also that D^2 has simple spectrum,
`U intersect D^2U=0`, and `b notin U+D^2U`. The analogous family
from `pi(q),pi(D^2q+b lambda)` has dimension at most ell+1.
When pi(q)!=0, its vectors satisfy

    (D^2-dI)q in U+Cb.                                        (10)

The preceding pencil argument applies to the (ell+1)-dimensional
right side, and gives ell+1. When pi(q)=0 the lines lie in
P(pi(D^2U+Cb)), whose dimension is at most ell. In the reserved-only
case lambda=0 the bound ell suffices and b is unnecessary.

For a fixed line T and a fixed nonzero lift z on a projective chart,
the coefficients c,d in

    pi(p)=c*pi(z),  pi(Dp)=d*pi(z)

determine p injectively. A difference with c=d=0 would belong to
`U intersect D^(-1)U`, which is zero. Similarly the two coefficients
of `pi(q),pi(D^2q+b lambda)` determine (q,lambda) injectively: at
zero coefficients, q lies in U and `D^2q+b lambda` lies in U;
the assumptions first force lambda=0, then q=0.

Consequently the nonzero rank-one candidates in (7), with P recovered
by (8), have projective dimension at most

    ell+3.                                                     (11)

If the A pair is active modulo U, its line family has dimension at
most ell and the two pairs have at most four linear parameters on
a fixed line. Projectivization subtracts one. If the A pair vanishes
modulo U, then p=0. The B line family has dimension at most ell+1,
with at most two linear pair parameters, giving projective dimension
at most ell+2. This includes the coefficient-zero and singular-pencil
cases, as well as the reserved-only specialization.

## 4. The saturated rank-two relation spaces

The coefficient space of a relation among the four columns in (7) is

    V=P1 tensor A + span(1,T^2) tensor B,  dim A=dim B=1,        (12)

of dimension four. Let S be a two-dimensional relation space and
let q be its generic row rank over C(T).

If q=1, then S is exactly the whole A pair or exactly the whole B
pair. Here is a direct proof of this two-column saturation statement.
If projection of S to the A polynomials has a kernel, it contains
a nonzero pure B row. Rank one then forces every row to be pure B,
and dimension makes S the full B pair. Otherwise that projection
is an isomorphism onto P1. Choose rows

    (1,c+dT^2),  (T,e+fT^2).

Their determinant `e-cT+fT^2-dT^3` vanishes identically only when
c=d=e=f=0. Thus S is the whole A pair.

For the actual equations, the whole A pair forces p,Dp in U, hence
p=0. The whole B pair forces q,D^2q+b lambda in U, hence q=lambda=0.
The latter uses b notin U+D^2U when the special source is present.
In either case the candidates have affine dimension at most gamma,
and projective dimension at most gamma-1. The two cases are discrete;
no Grassmannian relation parameter or independent U-valued right sides
remain in these saturated strata.

If q=2, choose a basis of S on a Grassmannian chart. Its two-by-two
polynomial matrix has first-column degrees at most one and
second-column degrees at most two. Its nonzero determinant has degree
at most three. At the fixed nodes, the total rank deficiency is at
most three: a rank-one value consumes a determinant root, and a
rank-zero value consumes multiplicity at least two.

The two relation right sides have at most 2ell parameters in U.
For a fixed special coefficient lambda they determine p,q except
for at most three scalar parameters at the deficient nodes. The
relation space belongs to Gr(2,4), of dimension four; lambda adds
at most one. Formula (8) then determines P uniquely. Thus this
rank-two stratum has affine dimension at most `2ell+8`, and
projective dimension at most

    2ell+7.                                                    (13)

There are finitely many node-deficiency patterns and Grassmannian
charts. Counting them adds no dimension. In the reserved-only case
one can subtract one further parameter, but the uniform bound (13)
is sufficient. The simultaneous scaling of all candidate coordinates
makes projectivization legitimate while S remains fixed.

## 5. Full rank-stratum bounds for the actual system

Assume

    U intersect DU=U intersect D^2U=0,
    b notin U+D^2U when lambda is present,                      (14)

and assume the ordinary scalar response P is injective on its source.
Let r be the rank modulo U of the four columns in (7).

For r=4 the ambient unknowns (v,source) have projective dimension
a+gamma-1. For r=3 choose one nonzero relation up to scale. Substitution
of (7) gives a coefficient on v of the form

    A D^3+B D^4+C I+E D^2,                                   (15)

whose polynomial is nonzero and has at most four node zeros. The
remaining ordinary and special source has gamma parameters, its
U-valued relation right side has ell, and the relation belongs to
P3. The projective candidate bound is gamma+ell+6. For r=2 use
Section 4, and for r=1 use Section 3. For r=0, (14) forces p=0,
q=lambda=0, and then P=0, so no nonzero candidate remains.

The complete sufficient bounds are therefore

| r | Projective candidate dimension |
|---:|---|
| 4 | a+gamma-1 |
| 3 | gamma+ell+6 |
| 2, saturated q=1 | gamma-1 |
| 2, q=2 | 2ell+7 |
| 1 | ell+3 |
| 0 | empty |

Each fixed rank-r candidate imposes kr independent conditions on the
k ordered rows of X in U-perp. Suppose

    ell<=gamma-rho+2.                                         (16)

Then all the above dimensions are strictly less than kr under (2)
and a>=97. Rank four is strict because 4k=a+gamma. For the other
nontrivial bounds, the respective margins are bounded below by

    3k-(gamma+ell+6) >= [5(a-gamma)-38]/4,
    2k-(gamma-1) = (a-gamma+2)/2,
    2k-(2ell+7) >= [3(a-gamma)-28]/2,
    k-(ell+3) >= [3(a-gamma)-26]/4.                            (17)

All are positive since `a-gamma>=2a/7` and a>=97. Thus generic
actual X in U-perp makes the entire square augmented system injective.
Full row rank k of X follows as well: otherwise each of the four
row blocks has rank at most rank X<k, precluding augmented rank 4k.

These estimates use every actual source coefficient and every rank
stratum. They do not replace P by an arbitrary independent matrix
entry or infer a uniform result from a finite example.

## 6. Actual input injection for large reserved projections

Let I be an inside-W reserved lower ideal of gamma cells. Write J
for its long projection, j=|J|, and E=gamma-j. Its nonempty first
levels number ell<=E+1. Suppose j>=rho-1, giving (16).

Use the distinct nonzero roots of Q_a(T)=T^a+T-1. Their squares are
distinct. The pinned bilinear actual-response theorem gives

    c_rho=2rho-floor(rho/2)-1

as a uniform matrix-rank-stratum codimension for its kernel, and
supplies independent response columns after deletion of any E node
coordinates whenever `j+E=gamma<=c_rho`. This hypothesis holds:

    c_rho-gamma >= (rho-44)/14>0,
    rho>=47, gamma<=5(2rho+3)/7.                              (18)

Choose the corresponding actual reserved polynomial bases. Their
changes fix the star marks and preserve the actual radial homogeneous
rank. At level zero use alpha0=1. At every higher first level choose
a disjoint set of nodes on which its response subspace restricts
invertibly, and let alpha_i be its indicator. The deletion property
proves that the resulting ordinary scalar-response map P is injective
on all gamma source cells. This is a nonempty open condition on the
first covectors with alpha0 fixed.

Independently, (14) without b and independence of the ell first
covectors hold on a nonempty open: take alpha_i=D^(3i)1. All required
exponents are distinct and at most 3ell-1<a. Indeed (16) and (2)
give

    3ell-1 <= (9rho+80)/7 < 2rho+3=a.                          (19)

The two opens intersect. The actual reserve is large enough for these
ell covectors, even if gamma>delta:

    delta-ell >= [5(a-gamma)-14]/4>0.                          (20)

Apply Section 5. First-coordinate transport sends the independent
rows and the selected annihilator covectors to the fixed mixed star
tuple and its chosen coordinate covectors. This detects every large
reserved projection in the stated range.

## 7. Actual long-star stripes beyond the old reserve bound

For an inside-W B-star stripe put t=gamma-rho. It contains one special
cell, its rho reserved base cells, and t-1 further ordinary cells.
The pinned star-stripe response construction remains valid here with
the following explicit bounds; its former incidence bound is replaced
by Sections 3--5.

Assign the base C coordinate tail T^4 and the reserved B tails

    T^(a-2-b),  0<=b<rho.

If the additional projected C columns have heights lambda_c and
total e<=t-1, assign them powers `4+sum_(v<=c)lambda_v`. These
distinct powers are at most t+3<=s+1, because

    t<=gamma-rho<=(3rho+15)/7<=rho-1.                          (21)

They are genuine members of the inherited reserved-tail lists. The
ordinary product degrees fill precisely the interval

    s+3,...,a+e,  of length j=rho+e.                           (22)

They remain within the saved exact overflow range. The exceptional
first-overflow constant is retained. The response columns are
independent and have minimum nonzero node support at least a-j:
the below-overflow monomials, the exceptional constant and the
high-overflow polynomials have the pinned consecutive coefficient gap.

There are `E=gamma-1-j` further first-level ordinary cells. Since
gamma<a, deleting any E nodes preserves the projection rank. The
same disjoint-node-set argument makes the gamma-1 ordinary responses
P independent. Here ell<=E+1<=t, so in particular (16) holds.

In addition impose U intersect DU=0 and

    U + D^2U + C D^4 alpha0  a direct sum.                     (23)

With alpha0=1 these are nonempty open conditions, witnessed by
alpha_i=D^(3i)1: exponents 3i,3i+2 and 4 are distinct and below a.
They intersect the ordinary-response injection open. Formula (6)
gives exactly the corrected actual system (7). Sections 3--5 therefore
detect the entire stripe, including its special coefficient. Swapping
the actual B and C factors handles the other long axis.

The only uses of the old stripe construction here are its exact
overflow response, support proof and actual special column. Conditions
(21), gamma<a, (19), (20) and (23) check their needed slots, deletion
and first-covector hypotheses directly. No obsolete requirement
delta>=gamma is retained.

## 8. Complete fixed-plane classification in the larger range

For the mixed star tuple the full mixed tangent span is

    A tensor b_star tensor c_star
     +M tensor B tensor c_star+M tensor b_star tensor C.         (24)

This identity holds in the extended long spaces as well. Thus changing
the row basis of M preserves the full actual mixed tangent span and
the number k of points. For the closed-locus argument use the actual
common-long-line head family of the constructions. It is preserved
by those row-span changes; detection by it implies detection by the
full actual family.

The exact core conormal sectors are

| Long sector | Allowed first covectors |
|---|---|
| reserved x reserved | A* |
| star x reserved or reserved x star | W |
| star x star | 0 |

Choose a complete first dual flag with W as its initial delta segment,
and its full triangular group. Its contragredient preserves M, so
(24) justifies its use. In each long dual space use the reserved
triangular group, star scaling and unipotents adding reserved
covectors to the star covector. The product is connected and solvable;
its torus has distinct characters on the coordinate tensor lines.
Fixed planes are coordinate lower ideals in these allowed sectors.

Under (2), gamma<a-2=2rho+1 and gamma<2delta+1. The lower-closure
counts therefore give exactly:

1. Inside-W reserved lower ideals, or such ideals with one complete
   one-sided long-star stripe. A higher first/opposite reserved index
   at a star cell would force 2(rho+1) cells; both star axes would
   force 2rho+1 cells.
2. When gamma>delta, a first-direction stripe: the full W-column at
   the least reserved cell B0C0, a prefix of tau>=1 first directions
   outside W at that cell, and E=gamma-delta-tau other reserved cells
   with first directions in W.

An outside-W cell at any second long coordinate forces 2(delta+1)
cells. Outside-W star sectors are forbidden by the actual core
equations. An outside-W first stripe and one long-star cell together
would require at least delta+rho+1>=min(2delta+1,2rho+1)>gamma
cells. Thus the two types do not coexist. When gamma<=delta there
are no outside-W cells. This accounts for the full core conormal,
including the newly allowed first-direction stripes.

## 9. Inside-W small projections and the actual shared-factor assembly

Only the range gamma>delta needs a new small-projection construction;
the inherited full theorem handles gamma<=delta. Suppose an inside-W
reserved ideal has j<=rho-2 long projection cells. If its B-row lengths
are r_b, put h_b=sum_(b'<b)r_b'. Assign B powers s+1+h_b and C powers
4+c. These extend to the full actual reserved tail bases. On the
selected cells their labels h_b+c are distinct, range from zero to
j-1, and have common least value zero at B0C0.

The exact source in (3) of `NU1_CHAIN_RECEIVERS.md` is

    g(alpha_i tensor beta_b tensor chi_c)
      =c_bc D^(s+3+h_b+c) alpha_i,  c_bc>0.                    (25)

The condition j<=rho-2=s-3 gives h_b+4+c<=s, exactly the actual
no-overflow hypothesis. All exponents are at least s+3>=4. The
mixed source corrections vanish because both long covectors are
reserved. No annihilator assumption on alpha_i was used to obtain
the formula itself.

Use B-d five-slice blocks and d seven-slice blocks, with

    B=(a-gamma)/2,  d=(5gamma-3a)/4=gamma-delta.                 (26)

The counts are nonnegative integers because d>=1 and d<=B by (2).
`NU1_CHAIN_RECEIVERS.md` proves the exact a,k,gamma,delta sums and
the full local repetition-pattern theorems. Each first row of the
ideal contains its base long cell and has distinct exponents. Its
number ell is at most delta. The saved general ordered-allocation
theorem therefore applies with d deficit bins of capacity five and
B-d ordinary bins of capacity three. Its unique leading determinant
coefficient proves independence of all gamma columns using the same
alpha_i at every cell of first index i.

All first covectors can be independent in the global reserve by a
simultaneous nonempty open condition. Positive block scales produce
distinct actual nodes and squares while preserving the homogeneous
quotients. Transport to the fixed star tuple now detects every
inside-W small-projection plane. The cases gamma=delta and lower
are already covered by the inherited theorem, so there is no boundary
remainder requiring an artificial padding output.

## 10. Whole first-direction stripes outside W

Let the second type in Section 8 have tau outside directions and
E=d-tau additional reserved cells. Its long projection size satisfies

    j<=E+1<=d<=B<a/5<=rho-2.                                 (27)

Here B<a/5 follows from gamma>3a/5. Thus all its inputs have the
literal monomial form (25), including first covectors outside W.
Let n0=s+3 be the base exponent.

In the same five/seven-block assembly, M_n0 is injective on the full
W, by the local chain theorem. Its image S has dimension delta. The
quotient of the whole residual space V by S has dimension d, one
line on each seven-block. For every other projection exponent n,
the map M_n from the block reserve onto that quotient line is onto,
by (10)--(11) of the local paper.

Choose a basis alpha_0,...,alpha_(delta-1) of W for the full base
column. The E additional cells can have independent images in V/S.
To prove it with shared first covectors, use any E of the d seven
blocks, one quotient output each. Their block components of each
alpha_i are independent parameters. Scale a block's nodes by R_g and
the i-th first component there by R_g^(Mi), with M exceeding the
finite exponent range. Distinct cells have distinct weights Mi+n.
The lexicographic leading determinant assigns one unique cell to
each selected block; every scalar local factor is a nonzero linear
polynomial by quotient-surjectivity. The coefficient is their
nonzero product. Thus the required E-column determinant is nonzero.
It intersects the nonempty open of full W bases.

Finally M_n0:A*->V is onto, since it is an invertible diagonal map
followed by a quotient. Its induced map A*/W->V/S is onto. Choose
tau further first covectors whose images complete the E extra
columns in the d-dimensional quotient. Their classes are independent
modulo W. They give exactly the required outside-W prefix at B0C0.

Transport the resulting W basis and outside prefix to the prescribed
adapted flag. The contragredient preserves M; any change in its row
basis is legitimate by (24), with the same k actual points. Hence
this is detection of the entire first stripe at the same mixed
tangent-space orbit, including all its extra reserved cells. It is
not merely an assertion about a single-long-cell source.

## 11. Completion, unrestricted openness and limits

For gamma<=delta use the inherited full theorem. For gamma>delta,
Sections 6--10 detect every fixed plane listed in Section 8. The
planes missed by all admissible heads in the actual common-long-line
family form a closed invariant subset of Gr(gamma,K): detection by
a fixed admissible head is open. If that subset were nonempty, the
inherited Borel fixed-point theorem would supply one of the already
detected fixed planes. Thus it is empty, proving the full theorem.

The inherited unrestricted openness theorem applies to the same raw
strip-column count and actual-factor family, including kernel jumps.
Its open meets the expected-core-rank open because

    k<=(3a)/7<s,  k<=a,  k-1<=(s-1)^2.

The expected core conormal dimension
`Z=as^2-k(a+2s-2)` exceeds gamma; the old bound
`Z>=s(2s-1)(s-1)>2s>gamma` remains valid since k<=s. Smaller
subspaces extend to gamma-planes. The exact-budget stacking interface
therefore receives the full new cap (3), with all critical remainder
values included.

The prior nu3 theorem is not altered by this note. Combining the two
caps in a tail requires the separate exact ceiling/parity arithmetic.
Nor does an improved tail resolve all smaller widths of the assigned
parent. No finite rank experiment is used as a substitute for any
all-dimensional assertion above.

## 12. Source and verification boundary

The pinned inputs are recorded in `SOURCE_MANIFEST.json`:

* The full old nu1 theorem and the generic actual-response/deletion
  lemmas are in
  `../../linear-surplus-and-attainable-kernel-jets/ferrers/LINEAR_SURPLUS_UNIVERSAL_DETECTORS.md`.
* The exact overflow and actual star correction are in that directory's
  `sources/HIGHER_OVERFLOW_FORMULA.md`.
* The star-stripe cumulative-height assignment and coefficient-gap
  proof are in `sources/SQRT_SURPLUS_UNIVERSAL_DETECTORS.md`, Sections
  4 and 6; their old incidence restrictions are replaced here.
* `NU1_CHAIN_RECEIVERS.md` proves the new five/seven local maps from
  the actual nu1 equations. The general allocation theorem is the
  frozen `../../beyond-common-reserve/relations/GLOBAL_ORDERED_ALLOCATION.md`.
* Unrestricted openness is the pinned `sources/OPENNESS_TRANSFER.md`.

`verify_nu1_cap.py` checks arithmetic margins, all exact block sums,
the endpoint and the source inequalities. `verify_nu1_chain.py`
checks the displayed rational matrices and symbolic identities.
These are exact transcription controls, separate from the paper proof.
