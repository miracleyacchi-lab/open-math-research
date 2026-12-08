# Uniform actual completion of the even-axis residual-line branch

2026-12-09 JST. This is a continuation of the actual residual-line
[criterion](../../../2026-12-08/shared-factor-first-order-completion/global/PROOF.md),
a proof of the canonical even-axis residual-line branch with at least
five own labels per plane, for any positive number of mixed labels.
It does not prove the full Friedland conjecture, the three-own-label
branch, or the higher-dimensional residual branches.

## 1. Local assumptions and the fixed carrier

Let P,A,B have dimensions 2,a,b. There are t own full labels and E
external first-arm labels, including a distinguished label 0. Assume

\[
2\le t<a\le b,\qquad
2ab-t(a+b)-2E=1.
\tag{1}
\]

Set r=t+E, L=a+b-2 and

\[
s=a+b-2t.
\]

Equation (1) forces t and a+b to be odd. Thus t>=3 and s>=3 is odd.
The retained exact pair theorem gives a one-dimensional generic
conormal after all t own long-arm conditions.

Keep the long pairs and the first directions of own labels 1,...,t-1
fixed, and vary only the first direction at label t. On an actual
coordinate open, normalize all t own long pairs to

\[
y_j=e_j,\qquad z_j=f_j \quad(1\le j\le t).
\tag{2}
\]

The distinguished long pair may simultaneously be normalized to
(e_*,f_*), with *=t+1. Take the fixed own directions pairwise distinct.
Before imposing the last own long arms, label t is an external label.
Its generic conormal K' has dimension

\[
2ab-(t-1)(a+b)-2(E+1)=L+1.
\tag{3}
\]

For every j<t, its cross cells (j,t) and (t,j) lie in the fixed
covector line annihilating x_j. If the moving direction x differs
from x_j, its last-own-arm condition forces each of these cross
cells to be zero. Define the fixed subspace

\[
V_0=\{F\in K':F(-,e_j,f_t)=F(-,e_t,f_j)=0
                   \text{ for every }j<t\}.
\tag{4}
\]

The entire t-by-t marked square is zero in V0. For every moving
direction distinct from the fixed own directions, the actual
one-dimensional kernel K(x) is contained in V0.

**Theorem 1.** Generically in the same actual factors,

\[
\boxed{\dim V_0=s+1.}
\tag{5}
\]

### Actual interpolation proof of (5)

Put m=a-t and n=b-t, so s=m+n. Before the E external radial
evaluations, the cell space defining V0 consists of:

- (t-1)s scalar cells in the fixed annihilator directions x_j-perp;
- s unrestricted two-component cells in row t or column t;
- mn unrestricted two-component cells in the unmarked rectangle.

Its dimension is

\[
D_{\rm car}=(t+1)s+2mn.
\]

The first group has an even number t-1 of distinct directions in each
unmarked column or row. Kill the unrestricted cells by their coordinate
rank-one probes. In each scalar strip, pair two distinct directions
using a sum of two coordinate vectors in the corresponding long factor.
Every such actual external first arm kills two independent dimensions.
There are no parity leftovers because t-1 is even.

Start with the coordinate probe at (*,*), which is the prescribed
distinguished label. Every prefix of this actual probe list removes
exactly two dimensions per label. Since

\[
D_{\rm car}-2E=s+1,
\]

its first E probes give a witness of (5). The number of imposed scalar
conditions gives the reverse bound. A nonzero original minor gives the
generic rank; it can be intersected with the rank opens in (3) and the
retained generic kernel-line statement. No independent quotient
coefficients are prescribed.

In particular, the cross conditions (4) have rank exactly 2(t-1)
on the generic K'.

## 2. An actual s-by-(s+1) pencil and a uniform upper bound

On V0 all marked-square cells vanish. The only remaining long-arm
conditions at the last own point are the a-t unmarked cells of
column t and the b-t unmarked cells of row t, evaluated against x.
Thus, after choosing a basis of V0, they are precisely

\[
B(\alpha,\beta)=\alpha B_0+\beta B_1:
V_0\longrightarrow\mathbb C^s .
\tag{6}
\]

The matrices B0,B1 come from the same actual factors. Generic
(\alpha,\beta) give rank s, and their kernel is K(x).
The signed maximal-minor vector

\[
g(\alpha,\beta)\in V_0
\]

is homogeneous of degree s, is not identically zero, and generates
K(x) on its rank open. Let C be the span of its s+1 coefficient
vectors. Then

\[
\boxed{\operatorname{span}_{x}K(x)=C\subseteq V_0.}
\tag{7}
\]

Indeed a linear functional vanishes on every kernel line on a
nonempty open if and only if it annihilates the polynomial g
identically, which is equivalent to annihilating each coefficient.
Any common polynomial factor of the maximal minors does not change
this coefficient span.

Let

\[
M_h(F)=\bigl(F(e_h,-,z_0),F(e_h,y_0,-)\bigr)\in W,
\quad h=0,1,\quad
W=y_0^\perp\oplus z_0^\perp.
\]

The span of all vectors attainable by moving this ONE own direction
and independently choosing the distinguished mixed component is exactly

\[
\mathcal T^{(1)}=M_0(C)+M_1(C).
\tag{8}
\]

Consequently

\[
\boxed{\dim\mathcal T^{(1)}
\le \min\{L,2(s+1)\}.}
\tag{9}
\]

This is an upper bound, not a maximality assertion.
In particular, whenever L>2(s+1), this one-parameter procedure cannot
make its attainable gradient span equal to W.

For t=3, C=V0 generally fails: the PGL2 argument in the
retained note makes the full own-slope attainable mixed image have
dimension at most two, irrespective of the larger carrier.
More directly, normalize the two fixed own directions to the coordinate
axes. Their diagonal stabilizer transports the moving kernel line
inside the span of the two fixed component tensors of one generator.
Hence C itself has dimension at most two, whereas s+1>=4.

### Uniform coefficient spanning for t>=5

**Theorem 2.** If t>=5, then generically in the same actual factors,

\[
\boxed{C=V_0,\qquad
\mathcal T^{(1)}=M_0(V_0)+M_1(V_0).}
\tag{9a}
\]

Here is an actual construction. Write t=2q+1, so q>=2, and keep
the coordinate normalization (2). Kill every free-core cell by its
coordinate external probe. The remaining carrier cells form s groups:
one group for each unmarked column and one for each unmarked row.
Each group has one unrestricted two-component cell U_l in the last
own row or column, and t-1=2q scalar cells a_{il} in the fixed,
pairwise distinct annihilator directions w_i, i<t.

Pair the 2q colors in each group. An active pair (i,j) is imposed by
the actual coordinate-long probe

\[
U_l+w_i a_{il}+w_j a_{jl}=0.
\]

An inactive pair is imposed by the same probe with the last-own
coordinate omitted, giving w_i a_{il}+w_j a_{jl}=0. Each of these
is a vector equation with two independent scalar constraints.
After q probes per group, U_l remains unrestricted and every colored
cell is determined by it.

Use four fixed colors 1,2,3,4. Link the s groups, with s odd, in
overlapping triples (1,2,3),(3,4,5),... . On one triple use
(i,j,k,h)=(1,3,2,4), and on the next use (4,2,3,1), alternating.
The left group has active pair (i,j) and inactive pair (k,h).
The middle has active pairs (i,h) and (k,j).
The right has active pair (k,h) and inactive pair (i,j).
The patterns agree on each overlapping endpoint. All remaining colors
are paired in inactive pairs.

For this triple take one actual cross probe whose marked coordinates
are i,k in both long factors, and whose unmarked coordinates are
exactly its row/column groups. It evaluates

\[
w_i(a_{i,\mathrm{left}}+a_{i,\mathrm{mid}})
 +w_k(a_{k,\mathrm{mid}}+a_{k,\mathrm{right}}).
\]

The other terms lie in the killed core or zero marked square.
The probe therefore supplies exactly the two displayed scalar
relations. This works whether its three groups are rows, columns,
or a mixture of the two.

Choose coordinates w_i=(-\lambda_i,1), with four distinct constants,
and w_\lambda=(-\lambda,1). Imposing the last own direction makes
U_l=w_\lambda u_l. The two edges of a triple both give, up to nonzero
constant factors, the ratio

\[
\frac{u_{\mathrm{next}}}{u_{\mathrm{previous}}}
 =\frac{\lambda_j-\lambda}{\lambda_h-\lambda}.
\]

Thus the edge sequence alternates two copies of
R1=(lambda3-lambda)/(lambda4-lambda) and two copies of
R2=(lambda2-lambda)/(lambda1-lambda).
The numerator zeros and denominator poles are disjoint.
Each new edge increases one denominator-pole order by one.
Consequently u_1,...,u_s are linearly independent rational functions:
in a nontrivial relation, take the largest index with nonzero
coefficient; its last added pole order is absent from every previous
term, which is impossible.

Their common denominator has degree s-1. After multiplying by it,
the s independent numerator polynomials have degree at most s-1,
so they span all polynomials of degree at most s-1.
The components of U_l=w_lambda*u_l then span all polynomials of
degree at most s. The corresponding kernel-vector coefficients are
therefore s+1 independent vectors in the s+1-dimensional carrier.

The probe count is exactly

\[
mn+qs+(s-1)/2
=[t(m+n)+2mn-1]/2=E.
\]

One coordinate core probe is the distinguished external label.
The cross cells (j,t),(t,j), j<t, do not occur in these probes;
before the last own direction they give the expected additional
2(t-1) dimensions of K'. Thus this tuple also lies on the required
rank opens (3) and (5). The chain leaves precisely one conormal
line at a generic moving direction.

Finally the coefficient-rank condition is a nonzero minor in rational
kernel/basis charts. Clear the nonzero chart denominators and intersect
with the other actual rank opens. This transfers the construction to
the generic common-factor space, proving (9a).

## 3. Moving each own direction in turn spans the full allowed system

Let Y and Z be the spans of the t own long factors, and define the
scalar bilinear-form space

\[
V=\{Q\in A^*\otimes B^*:Q|_{Y\otimes Z}=0,
                 \quad Q(y_e,z_e)=0\text{ for all external labels }e\}.
\tag{10}
\]

The own radial equations are automatic in this definition.
Ordinary scalar evaluation at E generic external pairs imposes E
independent conditions on the ab-t^2 dimensional square-zero space.
Hence, using (1),

\[
N:=\dim V=ab-t^2-E=\frac{ts+1}{2},\qquad
\mathcal H=P^*\otimes V,\qquad\dim\mathcal H=ts+1.
\tag{11}
\]

The ordinary interpolation statement used here is elementary: linearly
independent polynomial functions on an irreducible variety admit an
invertible evaluation matrix at a suitable tuple of points. Choose
successive points outside the zero set of a nonzero remaining function.
Thus generic point evaluations have the largest rank allowed by the
number of functions and points. Nonzero minor opens for finitely many
such spaces can be intersected on the same actual point product.

Fix generic own first directions x_1,...,x_t. On the square-zero
system H, the own long conditions at label j consist of exactly s
scalar equations, from its unmarked row and column. Write their joint
map as

\[
B:\mathcal H\longrightarrow\bigoplus_{j=1}^t\mathbb C^s.
\tag{12}
\]

Its kernel is the generic one-dimensional actual conormal K by the
retained exact pair theorem. Its source dimension is ts+1, so B is
onto. The carrier when only direction j is allowed to vary is exactly

\[
V_j=B^{-1}(0\oplus\cdots\oplus\mathbb C^s
                        \oplus\cdots\oplus0).
\]

Consequently dim V_j=s+1 and

\[
\boxed{\sum_{j=1}^t V_j=\mathcal H.}
\tag{13}
\]

Indeed every vector in the target of B is a sum of coordinate-summand
vectors, and their lifts differ from a given vector only by ker B,
which belongs to every V_j.

**Theorem 3.** For t>=5 and generic fixed common long factors, the
linear span of all kernel lines attained by varying the own first
directions is exactly H=P* tensor V.

For each j, Theorem 2 says that the one-direction family spans V_j.
Permuting the own labels gives t nonempty actual coefficient-rank
opens. Intersect them with the full-rank open for B and the scalar
interpolation open (11), so all statements hold at one tuple.
Equation (13) then proves the asserted spanning. Conversely every
actual conormal at distinct own directions has all its components in
V, because its entire own marked square is zero and all radial
conditions remain in force. This proves equality.

The quantifier on the common long factors is justified by clearing
nonzero kernel-chart denominators: a nonzero rank minor polynomial
has a nonzero coefficient when expanded in the own first-factor
variables. The locus where that coefficient is nonzero is a nonempty
open of the long-factor product. Thus generic long pairs can be fixed
before making any of the own-direction choices.

### Exact scalar gradient image

For a distinguished external pair (y_0,z_0), let

\[
G_0:V\longrightarrow W_0=y_0^\perp\oplus z_0^\perp,\qquad
G_0(Q)=(Q(-,z_0),Q(y_0,-)).
\]

Generically,

\[
\boxed{\operatorname{rank}G_0=\min(L,N).}
\tag{14}
\]

To prove this, simultaneously normalize the own factors and this
external pair to coordinates as in (2). The scalar square-zero
space has dimension ab-t^2. Adding the shared value condition
Q(y_0,z_0)=0 leaves dimension ab-t^2-1. The subspace with the whole
shared row and column zero has dimension (a-1)(b-1)-t^2. Both
spaces are genuine monomial spaces of bilinear forms. The remaining
E-1 generic external pairs impose their maximal scalar evaluation
rank on each, simultaneously. Their surviving dimensions are
N and [N-L]_+, respectively. Subtraction proves (14).

Theorem 3 implies that the span of actual mixed evaluations, while
varying the own directions and the mixed first component, is exactly
G_0(V). This retains every common long pair. The same conclusion
holds simultaneously for any finite number of distinguished external
labels by intersecting the corresponding nonzero minor opens.

## 4. Uniform completion for any number of mixed labels

**Theorem 4.** Suppose the canonical allocation on the largest even
axis has parameters

\[
\begin{gathered}
3\le a\le b\le c=2p\le(a-1)(b-1),\quad
D=a+b+c-2,\quad r=\lceil abc/D\rceil=pt+k,\\
k\ge1,\qquad 5\le t<a,\qquad
2ab-t(a+b)-2(r-t)=1.
\end{gathered}
\tag{15}
\]

Then its actual full r-point tangent system spans the ambient space.
In particular the Friedland generic-rank formula holds for every
format satisfying (15).

Each of the p plane blocks has t own labels and sees all the same
r long pairs. Its conormal is a line. There are k mixed labels. Set
L=a+b-2, u=a-t, v=b-t and s=u+v. The last equality in (15) gives

\[
2ab=t(L+2p)+2k+1,
\qquad \sigma=rD-abc=kL-p\ge0.
\tag{16}
\]

As before, t and s are odd. In fact s>=5. If s=3, then the ordered
positive integers u,v are 1,2, and (16) gives

\[
p=\frac52+\frac{3-2k}{2t}<3.
\]

Thus c=2p<=4, contradicting c>=b=t+2>=7. Therefore

\[
N-L=\frac{(t-2)s-4t+5}{2}\ge\frac{t-5}{2}\ge0.
\tag{17}
\]

By (14), the scalar gradient image at each mixed pair is its whole
L-dimensional receiver W_j.

Fix a generic tuple of all long pairs for which these statements and
Theorem 3 hold for every plane block. This simultaneous choice is
valid because every prescribed local actual-factor projection is
surjective, and the finitely many nonzero minor opens pull back to
one irreducible global factor product. The first directions of the
own labels in different blocks remain independent parameters.

For plane i, let T_i be the span of all actual column vectors of its
one-dimensional conormal in the total receiver

\[
W=\bigoplus_{j=1}^k W_j.
\]

For plane i, let V^{(i)} denote its scalar bilinear-form space (10),
with that plane's own long pairs. The mixed components x_{ji} in
different receivers are independent.
By linearity, their attainable span contains each receiver component
separately: take differences of two choices with all other components
fixed. Theorem 3 and (14) then give the exact equality

\[
\boxed{T_i=\bigoplus_{j=1}^k G_j(V^{(i)})=W,
          \qquad\dim T_i=kL\ge p.}
\tag{18}
\]

Choose p independent representatives, one from each T_i. Each is a
finite linear combination of actual attainable column vectors.
Expand a nonzero p-by-p minor multilinearly in these combinations.
At least one term is nonzero. Its one selected actual vector in each
block uses only that block's own first directions and its mixed first
components; all these choices therefore coexist with the fixed common
long pairs. The rank open can also be intersected with all required
nonzero-factor opens.

This constructs an injective actual mixed map from the p kernel
lines. The baseline conormal is their direct sum, so the full original
Jacobian is onto. The usual dimension lower bound then proves the
claimed generic-rank equality. No independently generic image spaces
or quotient coefficients have been substituted for actual factors.

Theorem 4 covers every canonical even-axis residual-one case with
t>=5, not only k=1. It does not cover t=3, positive residual dimensions
two or three, or a remaining three-dimensional block on an odd axis.

## 5. Fixed exact controls and their interpretation

The verifier uses one predeclared integer tuple per row, with the same
long factors and first directions at both primes 1009 and 1013.
It constructs K', the cross carrier V0, the last-own matrix pencil,
and the distinguished gradient maps from literal contractions.
The second prime reverses elimination row order. There are no
rank-dependent retries.

| (a,b,c); t | p | L | s+1=dim V0 | Observed kernel-line span | Observed attainable gradient span |
| --- | ---: | ---: | ---: | ---: | ---: |
| (7,12,16);5 | 8 | 17 | 10 | 10 | 17 |
| (10,11,12);7 | 6 | 19 | 8 | 8 | 16 |
| (12,17,54);5 | 27 | 27 | 20 | 20 | 27 |
| (4,9,12);3 | 6 | 11 | 8 | 2 | 2 |

In the first three rows the sampled kernel lines span the entire
carrier, and the gradient span attains the universal upper bound (9).
Thus these three finite controls agree with the uniform completion theorem.
Their generic ranks were already known; no new unresolved-format
coverage or uniform extrapolation is claimed.

The second row shows concretely why full W-span cannot always be
demanded from a single moving own direction: (9) bounds it by
16<19 for every generic configuration in that format.
The last row is a control of the t=3 PGL2 limitation, not a tensor
defect or a failure of the original conjecture.
An additional literal chain control at (a,b,c;t)=(7,12,16;5)
checks the probe count, carrier dimension, one-dimensional moving
kernel and full s+1 kernel-coefficient span at both primes.
On the same fixed integer long tuple used in the first row, a further
control keeps all five base own directions and moves each in turn.
Each carrier and each corresponding line-family span has dimension
10; their total spans both have dimension 46=2 dim V. The scalar
gradient and the attained gradient spans both have dimension 17=L,
at both primes. This directly checks the carrier-sum transcription
in Theorem 3 without adding any larger global Jacobian.

The finite-field computations certify nonzero rational minors in
characteristic zero: the known universal dimension bounds and
nonzero modular pivots permit the same kernel charts to be lifted.
The full actual global existence statement is supplied by the common-open
and independent-representative argument in Section 4; the verifier does
not independently assemble that large global Jacobian.

## 6. Exact scope

The carrier theorem, coefficient-spanning chain, all-own kernel-span
identity, scalar gradient formula and Theorem 4 are uniform symbolic
proofs. The computations check their transcription at fixed tuples;
the unbounded theorem does not rely on extrapolating them.

The three-own-label residual-one case, higher-dimensional pair
residuals, and constructions with a remaining triple block require
additional arguments. No full Friedland proof, novelty claim about
all previously known formats, or geometric Lean verification is made.
