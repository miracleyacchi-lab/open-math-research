# The short-diagonal nonsquare unsplit tests have no q=1 cases

Scope is FIRST_1000 §7, a>=1000, b>.11 a^3, c=L+t, 1<=t<100,
and its NEAR_DIAGONAL construction using
m=floor((2b+t)/4), low/high ownership m,m+1, and full receiver
i+1. We use the rank-rounding and integer allocation from those
papers. This supplement checks the local ranks actually needed
for nonsquare unsplit donors, not all G51/G52 general parameters.

Let M=m+u_i, K=b-m-u_g, d=2m-b+u_i+u_(i+1), n=d+1.
Then M-K-d=u_g-u_(i+1) is -1,0,1. Work on M>K and d>=1.
The square split and Delta=-1 leaves are handled independently by
the split two-slot supplement. Since 2m-b<=floor(t/2), we have
d<=51, n<=52, K>=b/2-t/4-1>10^7. Put e=M-K and
r=n e. Then 0<r<=52^2<K, M n=K n+r: the private length is
n, the enlarged third length ell=n+1. In particular
K-r-d>ell, K>=(d+1)^2 and floor((M+1)/ell)>=2.
There is no live q=1 case, no integral or high-capacity exception,
and no need for the archived bounded narrow finite-complement search.
The original width tests also have q>=2 on this domain.
All calculations are uniform; no dimensions are enumerated.

## 1. Ordinary private rank K*n

When n ceil(K/n)<=M, distribute ceil(K/n) disjoint evaluation
labels to each of n coordinate third slots. For each slot,
projected tests attain K: use G49A §1.1 with bins of length
ceil(K/n) on the K scalar middle entries, at most n bins; all cuts
are between entries, so the exponent cost is K<=M. On the chosen
labels each single-variable bin has enough distinct evaluation
slopes for ordinary polynomial interpolation. The remaining labels
can be ignored. These slot rank nonvanishings are opens in
the same projected middle data, slope values and W, so they
can be met simultaneously. The inequality holds for e>=d and
also for e=d-1 unless K=1 modulo n.

It remains to prove the narrow private rank for K=n h+1 and
M=n(h+1)-1. Here n>=3 (d=1 would make M=K). Use the monic
extraction of G49A §1.1 in an M-dimensional coefficient space
with n blocks: one ordinary block of size h, and d derivative
blocks of size h+1. All exponent positions 0..M-1 are used,
with last-included markers and maximal derivative width h+1.
There is no overlap and no unscaled leakage; after the permitted
row scalings the n vectors of the evaluation i are Vandermonde
vectors, one in each coefficient block. Write E_i for their
direct sum, of dimension n. A linear projection to the desired
middle space can be imposed on every coefficient vector in this
construction.

Divide the labels into n-1 groups of size h+1 and a final group
of size h. Give them coordinate third vectors in their respective
groups, except that one label i0 of the first group has third
factor e_1+e_n. In the coefficient space write U_1 for the span
of the h non-distinguished labels of the first group and U_2
for the span of the h labels of the final group. They each have
dimension nh=K-1. Both meet E_i0 in the same line L0 from the
short block, as h+1 distinct vectors are independent in each
long block; U_1 and U_2 are different (on any long block their
annihilating Vandermonde polynomials have different root sets).

Choose alpha_i annihilating U_i with independent restrictions
to E_i0 (possible because both restriction images are the whole
dual of E_i0/L0 of dimension n-1>=2). Also require alpha_i nonzero
on U_(3-i), a nonempty open since the subspaces are distinct of
equal dimension. All these open conditions intersect in the
same pair of annihilator spaces. In the joint kernel of the two
forms, of dimension M-2=K+n-4, choose a generic (n-2)-plane N0
disjoint from U_1,U_2,E_i0. This is possible by the Grassmann
dimension bound: the first two intersect the joint kernel in
dimension K-2, and the last in dimension n-2. Project through
N0 to dimension K. Groups of h+1 unchanged labels already
spanned the whole coefficient space, so their image fills all
their slots. In slots 1 and n the images of U_1,U_2 are
hyperplanes. On the corresponding two-dimensional quotient the
mixed evaluation i0 has rank two by the independent alpha_i
restrictions. This proves the missing private rank without a
generic-position assumption on the two hyperplanes themselves.
The minor at the monic limit persists at nonzero coefficient
scaling, as usual.

## 2. Original full-row rank M*n in ell=n+1 slots

The original layout has n complete bins of length M and a
trailing unused segment of length K-r>=ell. This leaves at least
one whole middle column untouched (the full layout ends at a
column boundary). Thus the sum of incident widths is at most
K-1+d<=M, even at e=d-1. Use the original no-overlap G49A
construction and exact cyclic module: determinant degree M,
simple nonzero slopes, full bin equations with the incident
coefficient columns. The kernel injects into the untreated
tail by the cut recursion as in the original G52B supplement,
with no overlaps/leaks used in this instance. Hence the rank
is M n. Unlike the private rank at K=1 mod n, this endpoint
does not require splitting any evaluation factor across slots.

## 3. Augmented diagnostic rank M*n+d, without added tangent rows

Lay out d complete derivative bins of length M+1 and one ordinary
bin of length M. Their untreated tail has length K-r-d>=ell
and again the width cost is at most K-1+d<=M. This is the
no-overlap G51A layout. For clarity the exact module argument
for this special all-complete layout is as follows.

Write M+1=q ell+v and use a weighted coordinate shift S by v
positions modulo ell. If v>0, first ell-v degrees are q,
last v are q+1 except j0 (the first of the last v), reduced
to q. If v=0, start with every degree q and reduce one to q-1.
The degree sum is M and all actual degrees positive. The
polynomial matrix H=I+S diag(T^degree) has M simple nonzero
determinant roots for generic nonzero weights, by choosing the
product on each permutation cycle. Use their left nullvectors
as the finite third factors. In the monic extraction at the
last included exponent of every derivative bin, its leading
covector is exactly Y w_(marker), after scaling. Thus take the
single diagnostic third covector supported on the axis S e_(j0).
In a bin of width w the finite tests force F=H G with
deg G_j < w-degree_j, by adjugate division and independence
of leading column coefficients. The extra highest-coefficient
test in a derivative bin removes exactly the possible
coefficient of G_(j0) at degree w-1-degree_(j0); a negative degree
is already absent. The identity term G has degree below w-1
since all actual degrees are positive.

The derivative cut recursion now agrees exactly with virtual
degrees q on the first ell-v and q+1 on the last v coordinates:
in width q+1 the reduced coordinate vanishes by the restored
bound; in width q+2 the incoming split has remaining size
s<v and its support is in the last s coordinates, excluding j0.
Thus the potentially remaining constant reduced coordinate
also vanishes there. If v=0 all derivative cuts are closed
and the restored degree bounds force zero. For the final ordinary
bin, for v>0 the degree split uses v-1 rather than v, with
the same shift. The incoming-support recursion before this
bin is already proved. With s=0 or s>v-1 its permitted G is
constant in the first ell-v+1 coordinates, further meeting
last s for s>0; with s=v-1>0 it is zero; with 0<s<v-1 the
incoming forces the constant low-degree part zero and leaves
the low-degree linear part plus a high-degree constant supported
on last s. In each outgoing split case the outgoing S times
the allowed vector is injective and of dimension at most the
number of remaining column entries. Its precise support is not
required because this is the last bin. When v=0, the ordinary
length q ell-1 follows a closed cut, and only the one reduced
constant remains, contributing at most one outgoing dimension.
Closed cuts kill prior derivatives by backwards recursion.
The complete kernel therefore injects into a space of dimension
at most K-r-d. That proves augmented rank M n+d. Diagnostic
rows test intersection with D only; they are not included in
the genuine supply count.

## 4. Shared parameters and genuine consequences

All three minima are nonempty opens in the same normalized
projected parameter space when the diagnostic is fixed in the
extra slot: carry the witnessed nonzero diagnostic covector to
that slot by a third-coordinate change. The private projection
open is nonempty for those same fixed coordinate slots because
the label coordinates there remain free. The complex module
root witnesses give real nonzero minors after clearing denominators.
Their finite intersection, also with the generic flag ranks,
gives an actual local residual plane of dimension r whose
intersection with D is zero: the augmented test increases rank
by precisely d. Here r+d<K, so this is exactly the required
minimum. G50B's fixed-quotient basis identification and
SPLIT_GLOBAL §3's vertical-dominance argument give independently
usable generic residual planes for different sources at one
actual common quotient. The true-row split/extraction,
pooling, and integer-grid consequences still use the pinned
SPLIT_GLOBAL and the already audited NEAR_DIAGONAL allocation.

Status M, for all live nonsquare unsplit local THREE-test inputs
of the specified FIRST_1000 short-diagonal route. The small-axis
or smaller-width uses of NEAR_DIAGONAL and unrelated q=1 G51A/D
budgets are not re-proved here. Exact source blobs pinned separately.
No computation, Lean, or remote writes.
