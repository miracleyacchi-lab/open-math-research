# Odd four-row critical rank: balanced unpaired branch

This proves the strict long-third odd a=4 branch with nonpositive
imbalance. For positive imbalance use the independent paired-stratum
supplement with the same arithmetic; the two branches are disjoint.
No rank samples enter this argument. The active domain is
b+2<c<3(b-1), a=4, R=ceil(4bc/(b+c+2)) odd; c<=b+2 is the
separate short/boundary branch.

## 1. Exact division into the two branches

Set R=2m+1, n=m+1, D=m-b, d=D+2, k=b-D-1, ell=c-n.
The strict lower bound c>b+2 implies R>2b so D>=0.
Since c<=3b-4 and the critical real rank increases in c,
4bc/(b+c+2)<=3b-10b/(4b-2)<3b-2, hence R<=3b-2.
Thus k>=d. We also have R<=b+c, by the integer bound from
4bc<=(b+c)(b+c+2), and R>c because b+c+2<4b.
Consequently n<=c-1 (indeed b+c<=2c-3), and 0<ell<m.
Put Delta=k ell-m d and sigma=R(b+c+2)-4bc>=0.
Direct substitution gives
    n(d+1)-(k+1)(ell+1)=3D+3-ell-Delta,
    sigma=3D+3-ell-2 Delta,
    m=k+2D+1.
For Delta<=0, ell<=md/k<=d+(2D+1)=3D+3. Hence
    md>=k ell,    n(d+1)>=(k+1)(ell+1).
This is the entire balanced branch, including Delta=0 and D=0.
For Delta>0 the first inequality really fails; use the paired
branch instead, not an unpaired numerical slot balancing.

## 2. Directional bin lemma including the asymmetric middle budget

In one direction let the source have N labels and N=b+f, so there
are f derivative vectors and two ordinary A-arm rows per evaluation.
Put s=f+2, let receiving quotient dimensions be K,L, and suppose
N>L, K>=s, N s>=K L. In the application we also have one of:

* b>=K+f+1 (the m-label source, including f=0);
* b>=K+f-1, f>=1, K>=3, L>=2 (the n-label source).

Set A=ceil(K L/s)<=N and write A=q L+v with 0<=v<L. Then q>=1
since K>=s. There are two layouts.

If q>=ceil(K/s) distribute K whole columns among s positive-width
bins, each of width <=q, which is possible since K>=s. Use two
as ordinary bins. Their widths w_1,w_2 can be supplied by a
common initial exponent block of length at least their maximum:
the f derivative widths sum to K-w_1-w_2, and even the weaker
middle budget gives an initial block at least w_1+w_2+f-1.
If v=0 the balanced layout necessarily applies, since K<=s q.

Otherwise v>0. Cut the flattened K-by-L rectangle into bins
of length A with only the last possibly shorter. At most s
bins are used, and the sum of incident widths is at most
K+s-1=K+f+1: each internal split adds one incidence and each
column is touched. There are at least two nonempty bins since
q<ceil(K/s) gives K>=s q+1 and A<(q+1)L, implying KL>A.
If b>=K+f+1, reserve any two nonempty bins for the ordinary
tests; the available initial exponent block is at least their
sum. This includes f=0 and a shorter second bin. If b>=K+f-1
with f>=1, reserve the first two *complete* bins. They exist:
T=K L>=6, 2 ceil(T/s)<=T follows from s>=3
(use ceil(T/3)<=(T+2)/3 and T>=4).
Each has width >=2 since A>L. Thus the initial block has
length at least w_1+w_2-2>=max(w_1,w_2). Fill remaining
unused derivative positions by empty bins. This proves the
specific exponent-room check; the even equal-count theorem
is not being invoked with a false equality b=K+f.

For fixed tested layout, use N distinct nonzero source slopes
and the monic interpolation basis P_j of EVEN_FOUR §2. Assign
all b retained exponents to an initial block of the length
just checked, then f derivative blocks of their incident widths
followed by one omitted marker each (empty derivative block
may still have its marker). Let the regular middle vectors be
the retained evaluations; then extracting each omitted
coordinate gives the f kernel directions. For a maximal
nonempty derivative width u-1, place such a block first and
use perturbation t^u in the first receiving direction.
The completed divided-difference identity extracts precisely
the u-1 preceding exponents of a marker. The marker exponent
is at least u-1, so the usual monic moment identity applies
(failure by cyclic wrap cannot contribute at that degree).
The first block never reaches the initial exponents; later
shorter blocks can only reach earlier derivative positions,
not the initial block. Multiply block coefficients by decreasing
positive powers of epsilon and normalize the rows before taking
epsilon to zero; earlier coefficients disappear. The monomial
factor of each block is nonzero at all nonzero slopes and is
removed by a row scaling. Assign the two receiving projections
on the initial block to the two ordinary bin polynomials
independently (they are distinct summand maps). The initial
length suffices for both. If all derivative blocks are empty,
no polynomial velocity or moment windows are required. This
is exactly the even-paper bin realization under the explicit
asymmetric room check above.

For clarity, the tested bin rank is a condition on these *shared*
unknown column vectors, not independently chosen bin unknowns.
Use the degree-A cyclic polynomial matrix I+S diag(T^q,T^(q+1)),
where the latter degree is on the last v coordinates and S
shifts by v weighted by a nonsingular diagonal. The A distinct
nonzero roots (chosen through independent cycle products) and
their left nullvectors give legitimate first and third test
parameters. At the roots the vector-polynomial equations are
equivalent by adjugate division to divisibility by this matrix.
Thus width <=q kills a bin; this proves the whole-column
layout. In the cut layout an incoming split with s_0 entries
remaining has its vector supported on last s_0 coordinates.
For width q+1 the multiplier polynomial is constant in the
first L-v coordinates; the intersection with the incoming
support and the shift give last L-v coordinates for s_0=0,
last s_0-v for s_0>v, and zero at s_0=v. For width q+2
necessarily 0<s_0<v, so the incoming constant forces just
a linear low-degree part and a high-degree constant in
last s_0 coordinates; the outgoing shift is supported on last
L-v+s_0 coordinates. In each case the outgoing vector
determines the entire bin on the incoming-supported solutions.
The possibly shortened final bin ends at a column boundary.
If its width is q+1 and it has an incoming split, its length
q L+s_0<A implies s_0<v, so the constant multiplier is zero.
Without an incoming split, such a width would have length
(q+1)L>A and is impossible. All other shortened widths
are <=q. Every closed cut therefore kills the entire chain
before it by backward substitution, including the last one.
Unused slopes beyond A do not decrease rank.

## 3. One unpaired original configuration and official grid

Put m labels in the two-plane G and n labels in its complementary
two-plane H. At a generic order-zero marked tuple the middle
lists of each group span B, their first slopes are pairwise
distinct within each group, and each third list is independent.
The literal C/B subtraction at source evaluation i detects
F_G(e_2,y_j,z_i) for every other label j in G; the own ordinary
A-arm handles j=i. Thus F_G vanishes on the G third factors,
and F_H similarly on H's. By the literal radial C-arms the
opposite forms take values in the actual quotient duals
(dim k or k+1), exactly giving unknown sizes k ell and
(k+1)(ell+1). There are no paired extra coordinates.

For each source direction the ordinary opposite A-arms and
the full-source-middle-kernel derivative tests are actual
rows: combine the C-minus-B subtraction at i,j with weights
w_j/(t_j-t_i) and the own A-arm in the second source direction
with weight w_i. At order zero this combination is zero
on the entire ambient space since sum_j w_j y_j=0. Therefore
its first derivative gives the genuine divided-difference test
against the opposite form (the diagonal completion uses an
ordinary opposite A-arm only). This is the same exact
first-order argument as for even rank.

The receiving radial quotient can be specialized freely on a
dense open. For K<b, EVEN_FOUR's companion pencil has surjective
restriction at each witness slope and a linearly independent
radial basis of kernel dimension 2b-K. There is a genuinely different
edge case K=b for the n-label source when D=0. Write the square
receiver map as P((1,t) tensor y)=(A-t B_*)y with B_* invertible
and B_*^{-1}A having distinct nonzero eigenvalues. At the b eigenvalues
the corresponding eigenvectors form a basis of the middle space,
so the b radial products are independent by projection onto the
first coordinate. They span the whole b-dimensional kernel.
These hypotheses hold on a nonempty open (a diagonal A and identity
B_* give a witness). The pencil is not surjective at the individual
radial slopes in this square case, and no companion rectangular
pivot at those slopes is asserted.
The chosen quotient consequently comes from the actual number of
labels in the receiving plane, not from independently assigned
tangent-surrogate data. The projected third factors for the
source are free away from the receiving third span. Over C,
the minors from the previous section therefore give nonempty
opens of the raw parameters for each direction. Specifically
for the m-label source f=D,K=k,L=ell, b=K+f+1; for the
n-label source f=D+1,K=k+1,L=ell+1, b=K+f-1. Both have
K>=s, N>L and the scalar capacities proved in §1.
The f=0 exception only occurs in the stronger-budget direction
and needs no derivative test. Since the G/H division is the
same unpaired split, both opens intersect in one irreducible
parameter family, along with the generic radial/middle/third
conditions. A nonzero rational conormal to the deformed
matrix would have a nonzero constant term after clearing
denominators and removing a maximal common power, obeying
both opposite tests; contradiction. Thus a literal full tangent
minor exists, over C and also as a nonzero integer polynomial.
Every entry has degree two, hence the minor has degree <=2abc.
Successive univariate interpolation on {0,...,2abc} gives
the required *one fixed tuple* of marks before choosing any
target tensor. This is the official marks-first conclusion.

Status M: all long-third odd R formats of nonpositive imbalance
as stated. The earlier paired note supplies the disjoint
positive branch; this note does not claim other first axes,
Lean, or official acceptance.
