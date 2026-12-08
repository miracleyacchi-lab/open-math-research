# Actual nu1 five- and seven-slice receivers for arbitrary monomial patterns

2026-12-08 JST. All spaces are over C, with the algebraic bilinear
pairing. This is an all-exponent paper proof for the actual nu1 model.
It is not a Lean formalization. Its inputs are pinned in
`SOURCE_MANIFEST.json`; no frozen predecessor is modified.

## 1. The literal residual quotient

For nu1, write a=2s+1, h=s and rho=s-1. At a mixed star tuple, X is
the matrix of first rows, and D is the diagonal matrix of pure nodes.
The saved actual radial elimination has homogeneous matrix

    H_X=[XD^3; XD^4; X; XD^2].                                  (1)

For reserved long covectors the actual mixed core-tail corrections
vanish. If P is their scalar response vector, their augmented equations
are

    XD^3 v=XD^4 v=X(v+P)=XD^2(v+P)=0.                           (2)

Set p=D^3 v and q=v+P. Then (2) is exactly

    [X;XD]p=0,  [X;XD^2]q=0,  p-D^3q=-g,
    g=D^3P.                                                    (3)

Thus whenever the first two matrices are onto and their respective
kernels are spanned by v0,w0, the residual source quotient is

    V=C^b / span(v0,D^3w0).                                    (4)

Independence of the two columns in (4) is also homogeneous injection
for (1). This quotient is obtained by eliminating actual variables;
it is not an independently chosen output matrix.

For the saved safe reserved tails, a B coordinate has power
`s+1+b0`, and a C coordinate power `l0`, where

    b0>=0, l0>=4, b0+l0<=s.

The exact response is

    P=c(b0,l0) D^(s+b0+l0-4) alpha,
    g=c(b0,l0) D^(s+b0+l0-1) alpha,
    c(b0,l0)=floor((l0+(b0 mod 2))/2)-1>0.                      (5)

The shift by three in g is retained in every use below. Formula (5)
is used only within its no-overflow range.

## 2. Odd chains and their actual homogeneous kernels

Let u>=2, b=2u+1, t_i=2^i for 1<=i<=b, and let X have u rows.
Row j, with 0<=j<u, has entries one at positions 2j+1,2j+2,2j+3.
Use each row once as an actual mixed first factor, with the common
star long factors. There are u mixed points on b first slices.

For every nonzero integer r, the matrix `[X;XD^r]` has rank 2u.
Indeed, put q=2^r. On a consecutive triple its two equations imply

    alpha_(2j+3)=q^(-1) alpha_(2j+1),
    alpha_(2j+2)=-(q+1)q^(-1) alpha_(2j+1).

All coordinates are determined by the first, and q!=1. In particular
the two kernels in (3) are spanned by

    v_(2j+1)=2^(-j),       v_(2j+2)=-3*2^(-j-1),
    w_(2j+1)=2^(-2j),      w_(2j+2)=-5*2^(-2j-2).              (6)

Put C=[v,D^3w]. The ratios of its second column to its first are

    r_(2j+1)=2^(5j+3),
    r_(2j+2)=(5/3)2^(5j+5).                                  (7)

They strictly increase along the positive nodes: consecutive ratios
are 20/3 and 24/5. Every two rows of C therefore form an invertible
minor. In particular rank C=2, the homogeneous actual head is
injective, and

    dim V=b-2=2u-1,   W=ker X,   dim W=u+1.                    (8)

More generally, the quotient map pi:C^b->V is injective on every
coordinate subspace supported on at most b-2 nodes: the complement
contains two independent rows of C.

## 3. Every high monomial and the distinct seven-slice hyperplanes

Define M_n:W->V by `M_n(alpha)=pi D^n alpha`. For every integer n>=4,
M_n is injective. To prove this, put

    f1(e)=(2^e-1)(2^e-2)/2,
    f2(e)=(2^e-1)(2^e-4)/4.

The j-th triple-row evaluations are exactly

    (XD^e v)_j=2^e f1(e)(2^(2e-1))^j,
    (XD^e w)_j=2^e f2(e)(2^(2e-2))^j.                         (9)

Consequently `XD^(-n)C` is a u-by-two Vandermonde matrix with nonzero
column factors and, after a common scaling, bases 1/2 and 16. Its
rank is two: the exponents -n and 3-n avoid the zeros of the relevant
factors when n>=4. Hence `D^n W intersect im C=0`.

For five slices (u=2), M_n is an isomorphism W3->V3. For seven slices
(u=3), its image H_n is a hyperplane W4->V5. These hyperplanes are
different for distinct n. Fix n0>=4. Multiplication by D^(-n0) and
application of X identify

    V/H_n0 = C^3 / im(XD^(-n0)C).                             (10)

For n!=n0 the induced map on W is `XD^(n-n0)`, modulo the right-hand
two-plane. The rank identity for `[X;XD^(n-n0)]` gives

    XD^(n-n0):ker X -> C^3 onto.                              (11)

Thus H_n maps onto the one-dimensional quotient (10), and H_n!=H_n0.
This also proves the quotient-surjectivity needed for whole
first-direction stripes, not merely for a single sampled monomial.

## 4. The five-slice simultaneous-column theorem

Take at most three distinct cells (i,n), with n>=4 and different n
whenever the first index i is the same. There is one alpha_i in W
per first index making all `M_n(alpha_i)` independent.

For three repeated cells use alpha=e2-e3+e4. It lies in W, and pi is
injective on its three-coordinate support by (7). The three columns
are independent by generalized Vandermonde at the positive nodes
4,8,16. For a repeated pair use alpha=e1-e2; its two coordinate
images are independent, and its two columns are independent for
distinct exponents. Any singleton can complete them because its M_n
is onto. The all-singleton case follows by successive surjectivity.
Subsets give all smaller cases.

The generalized Vandermonde assertion used here and below is the
elementary positive-root bound: a nonzero linear combination of r
distinct real monomials has at most r-1 positive zeros. Divide by its
least power and apply Rolle's theorem inductively. Real nonsingularity
implies complex nonsingularity for these real matrices.

## 5. The seven-slice simultaneous-column theorem

**Theorem.** Take at most five distinct cells (i,n), with integer n>=4
and different n within each first index. One can choose a single
alpha_i in W per first index so that all `M_n(alpha_i)` are independent,
except for the pattern of five equal exponents. That exceptional
pattern is impossible because all its columns lie in one H_n of
dimension four.

For one repeated group, use the vector with nonzero coordinates

    alpha_1=1, alpha_3=-1, alpha_5=1,
    alpha_6=1, alpha_7=-2.                                    (12)

It lies in W. Its five-coordinate support has complement {2,4}, so
pi is injective there. Every collection of at most five distinct
exponents is independent by generalized Vandermonde.

For a triple and a pair, use respectively

    e2-e3+e4,    e6-e7.                                       (13)

These lie in W, have disjoint supports of total size five, and their
support complement {1,5} has an invertible C minor. Each group's
monomial columns span its coordinate image. Thus all five are
independent, even when exponents in the two different groups coincide.

For two repeated pairs, use

    e1-e2,       e6-e7.                                       (14)

Their four coordinate images are independent. This handles the
repeated part of the pattern 2+2+1; its singleton is completed by the
argument below.

Suppose repeated groups and singletons both occur. The repeated
columns can be independent by (12)--(14), a nonempty open condition
in a product of W spaces. For each singleton exponent n additionally
require that their span R is not contained in H_n. Each added
condition is nonempty: a repeated group has two different exponents,
so it has an exponent m!=n, and H_m is not contained in H_n. The
source product is irreducible; all these finitely many nonempty opens
intersect. Then every singleton H_n maps onto V/R, so the singleton
vectors can be chosen successively independent.

If all five first indices are different and the exponents are not
all equal, choose one prescribed H_m different from the final H_n,
and choose its vector outside H_n. Extend to four independent vectors
from the prescribed hyperplanes; at each intermediate step their span
has dimension less than four. The final H_n is not their four-span,
so supplies a fifth vector outside it.

These arguments cover all seven partitions of five. For fewer than
five cells, add dummy cells with new first indices and a different
exponent if necessary, apply the five-cell result, and restrict.
The same alpha_i is used for every occurrence of a first index.

## 6. Exact assembly dimensions and the common first reserve

The five- and seven-slice blocks have respectively

| Slices | Mixed marks | Residual dimension | Common reserve |
|---:|---:|---:|---:|
| 5 | 2 | 3 | 3 |
| 7 | 3 | 5 | 4 |

Let a,gamma be positive odd integers with a+gamma divisible by four.
Put k=(a+gamma)/4, delta=a-k, and suppose gamma>delta. Define

    B=(a-gamma)/2,    d=gamma-delta=(5gamma-3a)/4.               (15)

These are integers and d>=1. Under 7gamma<=5a, one has d<=B.
Use B-d five-slice blocks and d seven-slice blocks. Their sums are
exactly

    5(B-d)+7d=a,
    3(B-d)+5d=gamma,
    3(B-d)+4d=delta,
    2(B-d)+3d=k.                                               (16)

The seven-slice blocks are the positive-deficit blocks of the saved
ordered-allocation theorem; each loses exactly one reserve dimension
relative to its output capacity. The five-slice blocks are ordinary.
Thus for any inside-W lower ideal with gamma cells and ell<=delta
first levels, whose labels are distinct in each row and have a common
least label, that theorem gives an allowed descending-prefix allocation
and a nonzero joint determinant. Only that theorem's abstract local
hypotheses are used: here the capacities are five and three, and its
general induction applies to these capacities without alteration.

In particular, independent z_ig variables fix the number of cells of
first row i sent to block g. Lexicographic scaling of the block nodes
then uniquely selects their descending label prefixes. The leading
coefficient is a product of the nonzero local minors above, so it cannot
cancel. This is not an inference from a merely feasible assignment.

Multiplying all nodes of one block by R_g preserves X, W and im C;
the two C columns scale by 1 and R_g^3, and an exponent-n input scales
by R_g^n. Thus the required determinant scaling is realized by actual
nodes and tails. Independence of ell global first covectors is another
nonempty open since ell<=delta. Positive block scales giving globally
distinct nodes and squares can be imposed on the same nonempty open.

## 7. Scope and sources

This paper supplies the actual local receiver and assembly hypotheses.
The complete nu1 fixed-plane classification, overflow cases and
first-direction stripes are proved in `FULL_NU1_FIVE_SEVENTHS_CAP.md`.
The local monomial assertion alone does not replace those obligations.

The exact nu1 model (1)--(5) is inherited from
`../../efficient-shared-marks-coefficient-one-tail/core/EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md`
and the actual-response proof in
`../../linear-surplus-and-attainable-kernel-jets/ferrers/sources/HIGHER_OVERFLOW_FORMULA.md`.
The descending-prefix determinant theorem is
`../../beyond-common-reserve/relations/GLOBAL_ORDERED_ALLOCATION.md`.
The chain recurrence also agrees with the older actual paired receiver,
but the present quotient has two columns, not its four-column nu3 image.

`verify_nu1_chain.py` recomputes the rational matrices, exact identities,
support memberships and partition coverage. Its finite checks are
transcription controls; the arbitrary-exponent proof is above.
