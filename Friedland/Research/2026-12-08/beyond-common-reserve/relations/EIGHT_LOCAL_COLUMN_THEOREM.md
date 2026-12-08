# A coupled eight-slice receiver for the two boundary remainders

2026-12-08 JST. This is an all-dimensional complex-linear paper proof.
It is not a Lean-verified geometric theorem. It uses the actual paired
radial reduction, with all factor coordinates shared literally.

## 1. Exact block and statement

On eight first-coordinate nodes `t_i=2^i`, put a five-node chain on
indices 1,...,5 and a three-node chain on indices 6,7,8. Let H have
the three rows supported on {1,2,3}, {3,4,5}, and {6,7,8}, all with
coefficients one. Let G have row space `H+C(e_1+e_6)`. Write

    W0=ker H,  dim W0=5;
    W=ker G,   dim W=4.

Choose two independent rows of H as paired rows X. If w is a third
row completing H, use `y1=(w+e_1+e_6)/2`, `y2=(w-e_1-e_6)/2` at E/E,
and their sum w at star/star. Thus H0=H and H1=G, with exactly seven
actual mixed points. The two new E rows are independent modulo X.

For a chain starting at a node T, its homogeneous kernels are

    v_(2j+1)=2^(-j),    v_(2j+2)=-3*2^(-j-1),
    z_(2j+1)=2^(-2j),   z_(2j+2)=-5*2^(-2j-2).

Extend these vectors by zero outside their chain. The homogeneous
radial image is

    C=span(v_5,D^3 z_5,v_3,D^3 z_3),

and the residual space V=C^8/C has dimension four. Put
`M_n(alpha)=[D^n alpha]` in V.

**Local theorem.** For every set of at most four distinct cells (i,n),
with integer n>=4 and no repeated n for a fixed first index i, there
are vectors alpha_i in W for which all columns `M_n(alpha_i)` are
linearly independent. The same vector alpha_i is used for every cell
having first index i. In particular the four equal-exponent case is
allowed. The property is a nonempty Zariski open in the alpha_i.

The proof uses the order five-chain first, three-chain second. Reversing
the blocks would require a different estimate in the four-column case.

## 2. Homogeneous injection and the single-exponent isomorphism

For every nonzero integer r, `[G;GD^r]` is invertible. The kernel of
`[H;HD^r]` has dimension two, one chain kernel on each chain, whose
first entries can be normalized to one. The two added equations on
those kernels have coefficient matrix

    [1,1; t_1^r,t_6^r],

whose determinant is nonzero. This is the actual E-side calculation
forcing p1=q1=0 for r=1 and r=2. The remaining star-side vectors are
exactly the four columns of C, which are independent on the two
disjoint chains. No source correction is discarded in this homogeneous
calculation.

For n>=4 the matrix `H_5 D^(-n)[v_5,D^3 z_5]` is invertible. This is
the two-row chain Vandermonde identity: its nonzero column factors have
possible integral zeros n=0,-1 and n=1,3, respectively, and its two
geometric bases have ratio 32. This is also obtained directly from
the displayed v,z coordinates: for x=2^(-n), its determinant is
`62 x^4 (x-2)(x-1)(2x-1)(8x-1)`, nonzero for n>=4.

Consequently `G D^(-n) C` is invertible if and only if the following
two-by-two matrix on the three-chain is invertible: its rows are the
sum over that chain and its first-coordinate evaluation. Put
`T=t_6=64`, `x=2^(-n)`. Its determinant, with this row order, is

    (T^(3-2n)/2) x (17-31x),                                    (1)

which is positive for n>=1. The off-block entry from e_1 in the last
row does not affect the determinant after the invertible five-chain
block has been eliminated. Thus

    D^n W intersect C = 0,
    M_n:W -> V is an isomorphism for every n>=4.                  (2)

This proves the homogeneous injection and fixes the exact four output
dimensions available to the local theorem.

## 3. An elementary monomial zero-count fact

A nonzero real linear combination of k distinct nonnegative integral
powers of t has at most k-1 positive roots, counting multiplicity.
For completeness, divide out its least power. If k>1, differentiation
leaves at most k-1 nonzero monomials. Rolle's theorem and induction
give the assertion; if the constant term is nonzero, a further zero
at t=0 is not counted or required.

In particular, if a nonzero four-term polynomial P with least exponent
n_min vanishes at 2,8,16, then `Q(t)=P(t)/t^n_min` has three distinct
positive roots. Its derivative has at most two positive roots, already
forced into (2,8) and (8,16). It is therefore nonzero on (16,infinity).
Since Q(16)=0, Q has constant sign there and its absolute value is
strictly increasing. Hence

    P(128)/P(64) > 2^n_min >=16  if n_min>=4.                     (3)

The ratio is positive. If P has fewer than four nonzero terms, its
three prescribed positive roots already force P=0. A real matrix
whose determinant vanishes over C has a nonzero real kernel vector,
so this real zero-count argument suffices for complex independence.

## 4. All multiplicity patterns

It suffices to prove the five partitions of four. A smaller family
can be enlarged to four cells with additional first indices, then
restricted back to the original cells.

The two chain quotient spaces have dimensions three and one. A
functional on the three-chain quotient is

    (38,31,17),                                                  (4)

which annihilates both `(1,-3/2,1/2)` and `(1,-10,16)`.

### Four cells with one first index

Take the single vector alpha with nonzero coordinates

    alpha_1=1, alpha_3=-1, alpha_4=1,
    alpha_6=-1, alpha_7=1.

It belongs to W. On the five-chain the three coordinate classes at
1,3,4 are independent: the complementary two rows 2,5 of
`[v_5,D^3z_5]` have nonzero determinant (-3052 with the stated nodes).
Thus a linear dependence among four distinct powers would give

    P(2)=P(8)=P(16)=0,
    31 P(128)-38 P(64)=0.

This contradicts (3), since 16>38/31. The four columns are independent
for every four distinct exponents n>=4.

### Two cells at each of two first indices

Use `beta=e_4-e_5` for the second first index. Its two distinct powers
span the two independent coordinate classes e_4,e_5 in the five-chain
quotient, by a two-by-two Vandermonde determinant. Independence of
those coordinate classes follows from a nonzero complementary
two-row minor of `[v_5,D^3z_5]` among rows 1,2,3.

Use `alpha=e_1-e_2-e_6+e_7` for the first index. It lies in W. Modulo
the two beta columns, the residual space is two-dimensional. The
five-chain quotient functional annihilating e_4,e_5 is
`(38,31,17,0,0)`, and the three-chain functional is (4). Set

    f(n)=31*4^n-38*2^n.

The two remaining coordinates of M_n(alpha) are exactly

    f(n) * (-1,32^n).                                           (5)

For n>=4, f(n)>0. Therefore any two distinct n give independent
columns. This proves the 2+2 pattern, regardless of coincidences
between an exponent in the alpha pair and one in the beta pair.

### Three cells and one singleton

Take `alpha=-e_2+e_3-e_4`. It belongs to W. Its three coordinate
classes are independent in the five-chain quotient, since the
complementary rows 1,5 of its two-column homogeneous image have
determinant 2046. Three distinct powers give a generalized Vandermonde
determinant at nodes 4,8,16, which is nonzero. The singleton can be
chosen to complete these columns using the isomorphism (2).

### Two cells and two singletons; four singletons

For the repeated pair use beta=e_4-e_5 as above. Choose each singleton
successively to complete the already independent columns, using (2).
For four singletons apply (2) four times. This completes every pattern.

Each displayed independence condition is a nonzero polynomial minor
in the relevant W coordinates. The resulting open conditions may be
intersected with any other nonempty open, such as independence of the
global first covectors after direct-sum assembly.

## 5. The two epsilon=4 boundary remainders

In the global notation set

    B=(a-gamma)/4, delta=(5a-gamma-4)/8,
    d=gamma-delta=(9gamma-5a+4)/8.

The actual paired-plus-three-mark pattern has epsilon=4. The earlier
5/7/9 plus perfect-four construction already covers d<=-2. The
9/11/positive-ten construction requires d>=1. This note supplies
the two intervening integer values:

| d | blocks | first dimension | residual dimension |
|---:|---|---:|---:|
| 0 | one eight-block, B-1 nine-blocks | 9B-1=a | 5B-1=gamma |
| -1 | one eight-block, one seven-block, B-2 nine-blocks | 9B-3=a | 5B-3=gamma |

For a>=257 these block counts are nonnegative. The common reserve
dimensions are respectively gamma and gamma+1, exactly delta. The
mixed point counts are `(3a+gamma)/4`; in particular the eight-block
has seven marks, and the seven- and nine-blocks have six and eight.
All paired first rows are independent; the two exceptional E rows
are independent modulo them. Thus the correct flag H0 inside H1 is
preserved.

The inherited seven- and nine-block local theorems allow any three
and five distinct cells, respectively. The present eight-block allows
any four. Apply the inherited hierarchical scaling proof with these
capacities: in each block, scaling its nodes by R and its i-th first
component by R^(Mi) makes cell weights Mi+n distinct. The leading
coefficient is a product of the local nonzero minors. Each block
supports every possible selected pattern, so no allocation restriction
is needed at these two boundary values. Intersect with independence
of all ell<=delta global first covectors, and choose positive distinct
block scales. Transport through the H0,H1 stabilizer gives detection
at the prescribed mixed tuple.

This proves the small-projection inside-W cases at d=0 and d=-1.
It uses the actual no-overflow monomials n>=L+2>=4 of those planes.
It does not change the original radial equations or count a residual
dimension in a perfect four-block.

## Sources and verification scope

The actual reduction, geometric chain identities and older local
5/7/9 theorems are in
`../../linear-surplus-and-attainable-kernel-jets/nu3/`:
`NONZERO_TAIL_PAIRED_REDUCTION.md` and
`GEOMETRIC_PAIRED_SCALAR_RECEIVERS.md`.
The flag H0 inside H1 and its actual-tangent-space stabilizer are
verified in `../first_stripes/FIRST_STRIPE_CLASSIFICATION_AND_RECEIVERS.md`.
The companion exact script checks the matrices, source supports and
the symbolic identities used above; the arbitrary-exponent conclusion
rests on the proof, not on a finite sample of determinants.
