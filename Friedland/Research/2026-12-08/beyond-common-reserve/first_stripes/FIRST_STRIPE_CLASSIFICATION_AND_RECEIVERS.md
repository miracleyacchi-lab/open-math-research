# First-direction stripes beyond the common first reserve

2026-12-08 JST. All spaces are over C, with algebraic bilinear pairings.
This is an all-dimensional paper argument, not a Lean verification. It
continues the exact actual paired model in the saved
`linear-surplus-and-attainable-kernel-jets/nu3/` notes. It neither changes
the frozen cap theorem nor asserts full universal detection beyond its
proved range: the remaining small-projection planes are specified below.

## 1. Statements and notation

Let `a=2s+1>=257`, `rho=s-1`, `L=s+1`, and let gamma be positive with
`gamma=a (mod 4)`. Choose epsilon in {0,4} so that

    u=(3(a-epsilon)+gamma)/8

is an integer. The mixed tuple has u independent first rows, each used
at both special diagonal long pairs. For epsilon=4 it also has two E/E
rows y1,y2 and one star/star row y1+y2, independent of the u paired rows
in the indicated two new first directions. Thus the point count is
`k=2u+3epsilon/4=(3a+gamma)/4`.

Write e=epsilon/4. Let H0 be the span of the first rows used at the
star/star pair, and H1 the span used at E/E. Then

    H0=H1, dim H1=u                         if e=0;
    H0 subset H1, dim H0=u+1, dim H1=u+2   if e=1.

Put

    W=ann(H1), W0=ann(H0),
    delta=dim W=(5a-gamma-epsilon)/8,
    dim W0=delta+e.

The long core spaces each have a rho-dimensional reserved part and two
special coordinate lines, denoted 0=star and 1=E.

**Classification theorem.** Assume

    delta < gamma < min(2delta+1,2rho+1).                         (1)

For the connected triangular group specified in Section 3, every fixed
gamma-plane in the actual core conormal is either an old plane inside
W, or a reserved lower ideal with the following new form. It contains
the entire W-column at the first reserved long cell B0C0, followed by a
nonempty prefix of tau first directions outside W at that same cell.
Every remaining cell has its first direction in W, and all its long
directions are reserved. There are no long-special cells in this new
case. When epsilon=4, the first new direction belongs to W0/W, so the
plane contains the complete W0-column.

**First-stripe detector theorem.** Under (1), and additionally

    11gamma <= 7a-epsilon,                                       (2)

each such new first-direction stripe plane has an actual admissible
width-two head detecting it, with precisely k mixed points at the same
mixed-tangent-space orbit. In particular this covers all these new
planes with `gamma<=3a/5` when they occur. The head may depend on the
plane. The proof uses 9/11-slice paired blocks and one explicitly coupled
10-slice block when epsilon=4. The 10-slice block has positive surplus;
it is not the old perfect four-slice block with fictitious extra output.

The theorem treats whole first-stripe lower ideals, including their
additional reserved cells. It is stronger than a single-long-cell rank
sample. It does not yet treat every small-projection lower ideal lying
entirely inside W when gamma>delta; see Section 10.

## 2. The complete actual core conormal, including the padding flag

For a special long pair e, summing the mixed tangent spaces over all
first rows spanning He gives

    A tensor b_e tensor c_e
    + He tensor B tensor c_e
    + He tensor b_e tensor C.                                    (3)

The same formula holds after the two head directions are included in
B and C. Consequently the entire mixed tangent space depends only on
the two subspaces H0,H1, not on their chosen row bases. Replacing a
row basis within either collection is an invertible change of its
long-arm equations; the repeated first-arm equations have the same
span before and after that change. The number of actual points remains
dim H0+dim H1=k.

In the core conormal K, the allowed first-covector sectors are exactly:

| Long sector | First-covector space |
|---|---|
| reserved x reserved | A* |
| star x reserved, reserved x star | W0 |
| E x reserved, reserved x E | W |
| star x E, E x star | W |
| star x star, E x E | 0 |

This follows by pairing (3) separately with each long coordinate
sector. The cross-special sectors annihilate H0+H1=H1. The diagonal
special sectors vanish because of the full A first arm.

In particular, for epsilon=4 it would be false to say that every first
covector outside W can occur only in the reserved x reserved sector:
the extra one-dimensional W0/W is allowed in the star-reserved sectors.
The dimension argument below, rather than an incorrect core equation,
excludes those sectors from the small fixed planes being considered.

For a fully reserved form `F=alpha tensor beta tensor chi`, all actual
mixed core-tail corrections vanish for every alpha in A*. Both beta and
chi vanish on the two special lines. This statement does not require
`X alpha=0`. Such reserved tensors satisfy all three actual core arms
even when alpha lies outside the common reserve.

## 3. Effective stabilizer and the fixed-plane classification

Choose a complete first dual flag with W an initial segment and W0 an
initial segment of one additional dimension when e=1. Take the full
triangular group for that flag. Its contragredient preserves H0,H1,
so (3) shows that it preserves the complete mixed tangent space, not
only the core kernel. It can therefore be used in the closed bad-locus
argument for actual heads. No claim that it fixes every individual
mixed first row is necessary.

In each long dual space, use a triangular group on the reserved part,
independent scalings on the two special lines, and unipotents adding
an arbitrary reserved covector to either special covector. These
preserve (3). Their reserved chains lie below the two incomparable
special coordinates. The full group is connected and solvable.

Its diagonal torus has distinct characters on the coordinate tensor
lines. Hence a fixed plane is a coordinate plane. Its cells form a
lower ideal in the product of the complete first chain and the two
long partially ordered sets, restricted to the allowed sectors in
Section 2. A forbidden special diagonal is not added to this ideal.

Number first covectors starting at zero, so W has levels 0,...,delta-1
and the least outside level is delta. Number reserved long coordinates
0,...,rho-1. The following lower-closure counts prove the theorem.

1. If an outside-W reserved cell has B-index or C-index at least one,
   its closure has at least `2(delta+1)>gamma` cells. Thus every such
   cell is at B0C0, and the first-chain order makes these cells one
   consecutive prefix. Its presence forces the entire W-column there.
2. The only possible outside-W long-special cell is at first level
   delta in a star-reserved sector when e=1. Its closure has at least
   `(delta+1)(rho+1)>=2rho+2>gamma` cells. Thus it cannot occur.
3. Any cross-special cell has at least `(rho+1)^2>gamma` cells in
   its closure. Any one-special cell at a higher first or opposite
   reserved-long level has at least `2(rho+1)>gamma` cells. Therefore
   all possible one-special cells have first level zero and opposite
   long level zero.
4. A B-special and a C-special cell together force at least
   `2rho+1>gamma` cells. This recovers the old one-sided long stripes.
5. An outside-W first stripe and even one long-special cell together
   force at least `delta+rho+1` cells. This number is at least
   `min(2delta+1,2rho+1)>gamma`. They cannot coexist.

Thus the new case consists of a first prefix of length delta+tau at
B0C0, with tau>=1, and E further reserved cells with first levels in W,
where

    E=gamma-delta-tau.                                           (4)

When e=1 the first added direction is exactly the level of W0/W. This
flag constraint is retained in the detector construction.

## 4. Exact scalar inputs without interpolation overflow

Let J be the reserved long projection of a new first stripe, and let
j=|J|. Its base long cell is B0C0. Every other projected long cell
accounts for at least one of the E additional cells, so

    j <= E+1.                                                    (5)

The exact reduction and safe monomial calculation are those of
`NONZERO_TAIL_PAIRED_REDUCTION.md`, Sections 1--4. In its notation,

    p0+D^L p1-D^3 q0-D^2 q1=-g(F),                               (6)

and all eight paired mixed equations have zero source corrections for
the reserved forms used here, regardless of their first covectors.

Choose the actual reserved tails adaptively to J. If its nonempty B rows
have lengths r_b, put `h_b=sum_{b'<b} r_b'`, use B-tail
`T^(s+1+h_b)` in that row, and C-tail `T^(4+c)` at C-index c.
These chosen monomials extend to the required full reserved bases.
For every cell (b,c) in J, the exact radial source is

    g(alpha tensor beta_b tensor chi_c)
      = c_bc D^(L+2+h_b+c) alpha,                                (7)

where `c_bc=floor((4+c+(h_b mod 2))/2)-1>0`. The projection labels
`h_b+c` are distinct, range from zero to j-1, and the base cell has
label zero. Formula (7) is valid when `j<=rho-2=s-3`, because then
`h_b+4+c<=s`; it has no interpolation overflow.

For the detector theorem put

    B=(a-gamma)/4, d=gamma-delta=(9gamma-5a+epsilon)/8.             (8)

The hypotheses give `1<=d<=B` and `B<a/9+1`. In particular (4)--(5)
give `j<=d<=B<=rho-2` for a>=257. Thus every input used below is an
actual nonzero multiple of `D^n alpha`, with n>=L+2. The least exponent
n0=L+2 occurs precisely at B0C0, and all other projection exponents
are distinct and greater than n0.

## 5. Arbitrary odd chain blocks and their reserve injection

The saved geometric receiver proof for 5/7/9 slices has a useful exact
extension. Let b=2v+1 with v>=4, use nodes `t_i=2^i`, i=1,...,b, and
let X have the v consecutive triple rows, whose nonzero positions are
`2j+1,2j+2,2j+3`, j=0,...,v-1. Every row is used at both special pairs.
The kernels of `[X;XD]` and `[X;XD^2]` are one-dimensional, generated
by the same vectors V and Z as in the saved proof:

    V_(2j+1)=2^(-j),     V_(2j+2)=-3*2^(-j-1);
    Z_(2j+1)=2^(-2j),    Z_(2j+2)=-5*2^(-2j-2).                  (9)

The recurrence proof never used v<=4. The first four rows of

    C_L=[V,D^L V,D^3 Z,D^2 Z]                                    (10)

have the saved nonzero determinant for every L>=4. Thus the actual
homogeneous head is injective, and its residual space
`V_b=C^b/im C_L` has dimension b-4=2v-3.

Let W_b=ker X, of dimension v+1, and let M_n be the map
`alpha |-> [D^n alpha]` to V_b. For n>=max(4,L+2), the saved identity
for `X D^(-n) C_L` has four nonzero column factors and four distinct
Vandermonde bases. For v>=4 its column rank is four, rather than the
row rank v used in the older v<=4 proof. Hence

    D^n W_b intersect im C_L = 0,                               (11)

so M_n is injective on W_b. At b=9 it is an isomorphism; at b=11 its
image has codimension one.

For b=11, fix n0>=max(4,L+2). Every M_n with n!=n0 maps W_b onto the
one-dimensional quotient `V_b/M_n0(W_b)`. To see this, multiply by
`D^(-n0)` and apply X. The quotient is identified with

    C^v / im(X D^(-n0) C_L),                                    (12)

and the induced input is `X D^(n-n0) alpha`. For every nonzero integer
r, the matrix `[X;XD^r]` has rank 2v: on a consecutive triple the two
equations determine the even and next odd entries from the preceding
odd entry, since `2^r!=1`. Its kernel is one-dimensional. Consequently
`X D^r:ker X -> C^v` is onto. This proves the assertion about (12).

The statements hold after all nodes in the block are multiplied by any
nonzero positive scale. X, W_b, im C_L, and M_n0(W_b) are unchanged
as subspaces; each input column is simply multiplied by the nth power
of the scale.

## 6. A coupled ten-slice block that respects W inside W0

This block has ten slices and nine actual mixed points. On nodes
`t_i=2^i`, split the first coordinates into two consecutive five-slice
chains. Let H be the four-row matrix formed by the two triple rows on
each chain. Put `v0=e_1+e_6` and let G have row span H+C v0.

Choose any three independent rows of H as the paired first rows X.
Let w be the fourth row, and set

    y1=(w+v0)/2, y2=(w-v0)/2.

Use the three paired rows at both special pairs, use y1,y2 at E/E,
and use y1+y2=w at star/star. There are 6+2+1=9 marks. Their first
row spans are precisely H0=H and H1=G, of dimensions four and five.

For every nonzero integer r, `[G;GD^r]` is invertible. Indeed the
kernel of `[H;HD^r]` is two-dimensional, one vector on each five-chain,
and each vector can be normalized to have first entry one. Restricting
the two remaining equations v0 and v0 D^r to those kernels gives

    [ 1        1      ]
    [ t_1^r    t_6^r  ],                                         (13)

whose determinant is nonzero. In particular the E equations force
`p1=q1=0` in the actual reduction.

Let V_i,Z_i denote the two five-chain kernel vectors from (9), extended
by zero to the other chain. The remaining star homogeneous image is

    C = span(V_1,D^3 Z_1,V_2,D^3 Z_2).                           (14)

It has dimension four. For example, for every n>=4 the matrix
`H D^(-n) C` consists of two invertible two-by-two Vandermonde blocks:
their column exponents are -n and 3-n, both avoiding the saved zeros,
and their geometric bases are distinct. This also proves directly that

    D^n ker H intersect C = 0.                                  (15)

The homogeneous head is therefore injective and its residual space
`V_10=C^10/C` has dimension six. Its local flags have dimensions

    W_10=ker G: 5,        W0_10=ker H: 6.

Equation (15) shows that M_n is an isomorphism from W0_10 to V_10 for
every n>=4. In particular it detects the mandatory additional W0/W
direction of an epsilon=4 first stripe. This is stronger than injection
only on W_10 and is needed for the fixed-flag transport below.

There is also a one-dimensional quotient `V_10/M_n0(W_10)`. Every
other monomial M_n is onto this quotient, by (13) with r=n-n0 and
the same argument as (12). The proof below does not need to spend this
quotient capacity on extra cells: it is already filled by W0_10/W_10.
Positive block scaling preserves every subspace just used.

## 7. Exact assembly at the prescribed mixed tuple

Let B,d be as in (8). The following counts are nonnegative:

| epsilon | 9-slice blocks | 11-slice blocks | coupled 10-slice blocks |
|---|---:|---:|---:|
| 0 | B-d | d | 0 |
| 4 | B-d | d-1 | 1 |

For epsilon=0 the total first dimension is `9B+2d=a`; for epsilon=4
it is `9B+2d-1=a`. Each block has four fewer residual dimensions than
first slices, so the total surplus is `a-4B=gamma`. The mark count is
exactly `(3a+gamma)/4`. The paired rows are independent, and in the
epsilon=4 case the extra y1,y2 are independent modulo them. Thus this
is the same paired-plus-three-mark pattern as the prescribed tuple.

Write `W_* = W` if e=0 and `W_* = W0` if e=1. The least monomial
M_n0 embeds W_* into the global residual space V, with

    dim V=gamma, dim W_*=delta+e.

After quotienting by M_n0(W_*), all 9-slice and 10-slice block outputs
are exhausted. Exactly d-e one-dimensional outputs remain, one on each
11-slice block. Every other monomial maps that block's common reserve
onto its one-dimensional output by Section 5.

## 8. Additional reserved cells and the outside first directions

Choose a basis alpha_0,...,alpha_(delta-1) of W. For each of the E
additional cells in (4), the source has the form
`D^(n_j) alpha_i`, with n_j>n0. Cells with the same first index have
distinct exponents. There are at least E available quotient lines,
because

    E=d-tau <= d-e.

The following argument makes these E sources independent modulo
M_n0(W_*), while retaining a complete basis of W. Assign at most one
source to each of E different 11-slice quotient lines. The components
of every alpha_i in different block reserves are independent variables.
For any selected cell and block, its scalar response is a nonzero
linear functional of that block component, by Section 5.

To prove a simultaneous nonzero minor, multiply all nodes in block g
by a positive scale R_g, and multiply the block component of alpha_i
by `R_g^(Mi)`, where M exceeds the range of all projection exponents.
The column weight in block g is then `Mi+n_j`; these weights are
different for distinct cells. In a lexicographic leading term of the
chosen E-by-E determinant, the largest scale exponent uniquely selects
one column at each successive block. Its coefficient is a product of
nonzero scalar response functions. They involve separate block
variables, even when a first index is repeated. The determinant is
therefore not the zero polynomial.

Independence of the delta first covectors is a second nonempty open in
the same product of block reserve spaces. Their intersection is
nonempty. Positive scales with globally distinct nodes can be imposed
simultaneously, since all identities are real and a nonzero polynomial
cannot vanish on a positive open box. This gives actual, distinct
values and distinct squares throughout the assembled head.

If e=1, take alpha_delta in W0\W. Its least-monomial image is already
independent of M_n0(W), by (15). Hence all delta+e mandatory base
columns and all E additional columns are independent. The remaining
number of base-cell first directions is tau-e. The map

    M_n0:A* -> V

is onto, because D is invertible and V is a quotient of the full first
coordinate space. Choose tau-e more first covectors whose M_n0 images
complete the preceding independent columns to a basis of V. They are
automatically independent modulo W_*; otherwise their images would
be dependent modulo M_n0(W_*). The total source count is

    (delta+e)+E+(tau-e)=gamma.

Finally extend the chosen first vectors to a complete first flag. The
parabolic preserving W (and W0 when e=1) acts transitively on the
resulting adapted flags. Section 2 shows that its action preserves the
full mixed tangent space, even when it changes the row bases. Transport
therefore gives an actual head detecting the originally specified fixed
first-stripe plane at the prescribed core. No step replaces its outside
first directions by vectors annihilated by all mixed rows.

This proves the first-stripe detector theorem.

## 9. Why split perfect padding would fail here

The old epsilon=4 padding is a direct perfect four-slice block. Its
residual space is zero. A first stripe contains the full common W
column, including the two-dimensional reserve supported on that block.
For a reserved source on those directions, every radial output lies in
the homogeneous image and its residual class is zero. If the mandatory
W0 direction is included, the padding-supported W0 has dimension three
and all three directions are invisible.

Thus a direct sum with that perfect block cannot detect these new
planes. This is an obstruction to that split construction, not to the
actual family. Sections 6--8 replace it by an explicit coupled block
with six output dimensions and preserve the extra W0 flag correctly.

## 10. Exact scope and the next remaining plane type

The preceding classification and first-stripe construction are new
all-dimensional arguments. The formulas for chain kernels, the actual
radial reduction, the safe monomial response, and the original
5/7/9 receiver are inherited inputs, not new results of this note.

Combining the present note with the sharper large-projection incidence
theorem does not yet give full universal detection beyond the common
reserve threshold. A plane lying entirely in W may have gamma cells
but only ell<=delta first levels, without containing the full W-column
at one long cell. The argument in Sections 7--8 uses that full column;
it cannot simply be applied to such a plane. A general simultaneous
column theorem for the 11-slice receiver, or a suitable global
allocation argument, is still needed for these small projections.

For example the 11-slice residual space has dimension seven, but a
single monomial maps its six-dimensional reserve into a six-dimensional
subspace. Seven independent first inputs at the same monomial cannot
be detected by that one block. Any local extension must retain this
constraint, even though a whole inside-W global plane cannot have more
than delta independent first levels. This is a specific remaining
obligation, not evidence for nonexistence of universal heads.

## Sources

* `../../linear-surplus-and-attainable-kernel-jets/nu3/NONZERO_TAIL_PAIRED_REDUCTION.md`,
  Sections 1--5: actual nonzero tails, mixed core corrections, radial
  quotient and safe monomial calculation.
* `../../linear-surplus-and-attainable-kernel-jets/nu3/GEOMETRIC_PAIRED_SCALAR_RECEIVERS.md`,
  Sections 1--3 and 7: chain kernel identities, the uniform four-column
  determinant, Vandermonde identities and hierarchical scaling.
* `../../ci-stability-and-universal-detectors/nu3/FULL_PAIRED_NU3_CAP.md`,
  Sections 2--3: prescribed epsilon pattern and frozen full theorem.
* `../relations/SHARP_RELATION_STRATA.md`: separate large-projection
  continuation and complete full corollary at `9gamma<=5a-20`.

The exact repository paths and source hashes are recorded in the
companion source manifest.
