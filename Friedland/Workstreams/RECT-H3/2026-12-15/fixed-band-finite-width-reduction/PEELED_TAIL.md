# Leading-band projected packet tail, and finite reduction for fixed (n,Y)

**M.** Independently audited, including the raw column rescalings and shared-extension ranks. In every strict H3 band
\(E=nL+Y\) with \(n\ge3,\ Y\ge2,\ a\ge2n+1,\ Y\ge a+n\),
the ordinary tangent map has full rank whenever
\(b\ge100a^2(n+Y)^2\). The proof uses two genuine peeled
cross rows out of an \(n\)-label donor, followed by the
actual high-pencil one-deficit coupling. In combination
with the safe projected width-tail for \(Y\le a+n-1\)
and the already audited arbitrary-leading batch theorem,
this gives a finite remaining set for every fixed \(n,Y\).
It does not certify that finite set.

An admissible band with \(Y>0\) necessarily has \(a\ge2n+1\):
\(c\le rL/E<r/n=( (a-n)b-n(a-2)-Y)/n\) and \(c>b\).

## Arithmetic and genuine peeled pair

Write \(K=r-nc>0,\ P=c-K,\ \sigma=KL-Yc\), and
\(u=\lfloor L/Y\rfloor,\ v=L\bmod Y\). The width pays
\(P\ge2K,\ u\ge\max(9,\lceil Y/2\rceil+2)\)
by \(c>(r-1)L/(E+1)\) and the preceding width-tail arithmetic;
\(K\le1+(a-n)(Y+1)/n\), \(c>(r-1)/(n+1)\),
and \(r\ge(a-n)b/2\) suffice.
Use \(P\) groups of \(n\) labels and \(K\) large groups
of \(s=n+1\) labels on the \(c\) basis directions.
Give the \(n\)-groups internal predecessor cycles
and balance them into large-source bins.

If no overflow use the projected reverse test below
without redirects. If \(c=Ku+j\) with \(j>0\), there are
\(j\) bins of \(u\) and \(K-j\) of \(u-1\) targets.
Each target originally has residual conormal dimension
\(Y\) after its predecessor grid. As in the \(n=2\)
packet proof, \(jY\le Kv\); write \(\delta=Y-v\).
Send exactly \(\lfloor\delta/2\rfloor\) whole ordered
two-cross packets to each high bin, no two to the
same target, obtained from distinct \(n\)-donors of
formerly low bins, at most \(\lceil v/2\rceil\) per low.
The same inequality \(j\delta\le(K-j)v\) and width gate
make this possible leaving an unchanged target in each bin.

The partial route is actual, as follows. At such an
\(n\)-donor, let raw label 1 move toward the high destination
with coefficient \(\eta\), label 2 stay stationary, and
labels \(3,\ldots,n\) move toward its old low receiver
with distinct coefficients \(\eta^{-d_j}\) for distinct
positive integers \(d_j\). The ordinary local kernel
is spanned by the \(n(n-1)\) true ordered crosses:
the dimensional count is \(nL-[nL-n(n-1)]\), and their
independence in the individual normalized arms follows
because the radial span meets their joint owner tangent
only in the \(n\) own centers. For ordered cross \(ij\)
the actual first derivative equals its rank-one tensor
times the difference of the two move vectors. Rescale
the two columns corresponding to labels 1,2 by
\(\eta^{-1}\); they go precisely to the high receiver.
Rescale each other cross column by the inverse of its
dominant coefficient; in the limit its image goes to
the old low receiver. These are invertible column
scalings for \(\eta\ne0\). Any nonzero limit rank minor
therefore gives a finite parameter true derivative.
Unpeeled donors use pairwise distinct weights as usual.

Thus in the limiting map the low receiving grid is its
\(n\times n\) predecessor grid with two off-diagonal
cells removed, and the high receiver's original grid
gains one disjoint \(2\times2\) peeled grid. Each
receiver keeps its own actual variable, now of dimension
\(y_i\in\{Y-2,Y,Y+2\}\). The sample independence
below proves these exact dimensions. All bin deficiencies
are zero or one, or positive surplus, exactly as for
the ordinary two-row packet argument. In particular
every total local section count satisfies
\(t\le L-Y+1\le b-n-1\). The sum of surpluses
covers all positive one-deficits because \(\sigma\ge0\).

## Actual geometry of the updated systems

A bin's fixed marks include its \(n k\) own groups, its
\(s=n+1\) source and all additional peeled labels
(\(\le Y\) from outside). For a low-to-high probe add
the two external unchanged groups (another \(2n\)).
Thus
\[
 f\le n\lfloor L/Y\rfloor+Y+3n+1 .
\]
Upon quotient by \(n\) owner directions of one recipient,
ordinary and partial predecessor grids have their own
independent \(n\)-first and \(n\)-second directions.
In the augmented receiver the peeled \(2\times2\)
second span is disjoint from the original pred second
span; each grid's first support is individually
independent, even where their sum overlaps. The same
second-separated sampling applies to the full source
\(s\times s\) matrix for compatibility tests, and to
projecting off one test pivot (each surviving first
block is independent whenever required).
All scattered equations fit: even the smallest
source-and-test quotient \((a-n-2)(b-n-2)\)
strictly exceeds \(f+n^2+4+s^2\) at these widths.
The same estimate pays the support-incidence rank-one
codimension in the larger owner quotient. Thus each
updated \(S_j\) (actual owner, predecessor cross, fixed
radial) has dimension \(r-f+y_j\), with post-free
receiver dimension \(y_j\).

For exact ordinary row evaluation geometry, the
rank-one loci inside the full, partial, or peeled
grids are all contained in their first/second grid
supports. With two grids, a rank-one mixture needs
its first line in the intersection of their first
supports, because their second supports are disjoint.
With a singleton outside atom, project off those
structured second axes, fixing its generic first
line, which lies outside each grid block; any correction
is zero. Smaller multi-atom supports have rank at
least two by independent first columns and second
projection, and full-size supports by surjective
second-variable incidence and the displayed area margin.
Thus outside the first owner, atom and grid caps,
each system's actual row evaluation image is the
annihilator of its own \(n\)-second span. A
predecessor-grid first cap can be divisorial only
for \(a=2n+1\) and a full/partial \(n\)-grid; at most
two systems have the same four-way (owner + pred)
labelled support and therefore such a fixed divisor.
All \(2\)-grid and mixed first caps have codimension
at least two because \(n\ge3\).
At a generic point of an affected divisor only its
corresponding \(n\) predecessor seconds can be added
to the owner conditions, so affected-row evaluation
dimension is at least \(b-2n\).

For \(t\) generic selected rows from these systems,
generic rank drop is codimension at least two:
two ordinary systems' images sum full \(b\), and
dependence has at most \(t-1\) coefficient parameters;
singleton ordinary image dimension is \(b-n\).
On a divisorial cap at most two systems are affected;
if a dependence uses at most one ordinary system it
has at most \(3(Y+2)-1\) coefficient dimensions versus
at least \(b-2n\) tests, so no generic drop on the
divisor. Other first exceptional positions already
have codimension two. Thus for every section count
below, including the external low probe, the
moving projective kernel bundle on ordinary full
rank first positions is integral, and its closure
spans the exact selected-section annihilator by the
pole-free rational-row-coefficient argument. No
square determinant or normality of the full zero
scheme is required.

At an ordinary pivot the allowed conditional image
has dimension \(L-2n\), from its owner directions.
At a receiver pivot its unique internal successor
may be exceptional, losing at most \(2(n-1)\) crosses
through that pivot, so at least \(L-4n+2\) remains.
Each ordinary pair of families' images sums full
because their owner \(n+n\) spans plus the tested
line fit \(a\ge2n+1\). Hall tests with a singleton
exception and repeated multiplicity \(\le Y+2\) follow
(the smaller supports cost at most \(2(Y+2)\) slots).
These projected image claims follow by quotienting
the test lines and making the remaining structured
grid/source cells and scattered products independent
as above; the pivot's own radial is already imposed.

## Ordinary reverse ranks and universal one-deficit pencils

Select \(y_i\) generic sections per receiver, and
generic free radials on the integral moving
component. At each source the \(s\) actual pivots
have \(s(s-1)\) directed pairwise overlaps. Choose
all fixed recipient weights pairwise distinct across
pivots, including one stationary zero. Each form's
full source crossed cells are freely assignable
in the owner quotient modulo its separate
predecessor second supports. Each compatibility
coordinate is therefore scaled by a nonzero
weight difference and has independent freedom.
The number of fixed columns is much larger than
\(s(s-1)\) at the width, even removing one receiver's
weights for its varying pencil. Full stationary
and moving-pivot list independence is by Hall.

For a bin with \(t\le L-Y\), these ranks give common
extension dimension at most \(r-s\) before \(f-s\)
exterior radials; for \(t=L-Y+1\) the exact bound is
\(r-s+1\) uniformly in the chosen receiver's
projective weight pencil (two independent
nonstationary weight vectors). The homogeneous
source tangent annihilator permits the independent
exterior rank, by the same one-sided projection
count. Its base comprises its two source-span
axes and its source-plus-one-atom products: quotient
by the \(s\) independent source axes, use the
same full-rank atom incidence with ample area.
Stationary independence gives \(U_G(\lambda)\cap D=0\).

For the one-deficit case work on an integral open
of the moving component over ordinary full-rank
first \(x\), removing every proper first cap of
this homogeneous base. The only remaining possible
base is \(y\) in the source second projective
\(n\)-space. Since it is disjoint from each owner
second span, a fixed such \(y\) gives \(t\)
independent section-coefficient tests, against at
most \(a-1+n\) position parameters, hence generically
none. At a generic point the homogeneous source
test gradients have dimension \(L-2s\) by quotienting
the source axes and test lines; area suffices.
Hall gives the \(t\) selected gradients plus two such
extra gradients independent. Indeed two ordinary
owner families already span full, and single family
multiplicity plus the two extra slots fits \(L-2s\).
These Hall witnesses live on the dominant component:
at fixed ordinary generic \(x,y\), conditioned
row spaces from distinct families sum to \(y^\perp\)
since their owner second spans plus \(y\) are
independent; row-rank Hall allows all \(t<b\)
independent rows. Thus the moving component's
homogeneous evaluation image has dimension at
least two, and no base on that open. The published
dependent-sample lemma gives codimension at least
two in the free radial products for each fixed
weight ratio; the parameter pencil adds just one.
One actual raw configuration therefore has exact
high injectivity at every ratio, rank-open by
proper projective projection.

The chosen unchanged receiver's other-target
transfer is onto by the smaller reverse test.
Its kernel has dimension \(Y-1\), so the uniform
high-penciled cokernel projections span its
\(Y\)-dimensional residual by the precise
dual \(\mathcal O(-1)\) lemma. A surplus low
source's slack maps injectively to an external
unchanged receiver's residual by adding its
\(s_{\rm slack}\) exterior probe sections on the
same integral moving-component witness; the
balanced scalar dimension and exact span
argument are identical to the original packet
proof. With only \(s_{\rm slack}\) external forms, the
total selected count is \(L-Y\). The external full
system modulo these selected probe forms has dimension
\(r-f+Y-s_{\rm slack}\): the selected-span intersection
is exactly those forms by the receiving-pivot Hall test.
The \(r-f\) free radial evaluations can therefore be
independent on that quotient as one further common open.
They recover exact actual dimension \(Y\), retaining the
probe forms whose balanced test kills the low slack.
Their label sets are disjoint because the chosen
receiver's predecessor remains internal.
Assign at most \(s_{\rm slack}\) high deficits per
low source. Vary each high receiver's pencil
independently to obtain independent slack
functionals in its low source; actual extra
cross coefficients (and the rescaled peeled
columns) give full first derivative. This ends
with a nonzero determinant polynomial in the
true factor perturbation parameters, first in the
common cross scale, then in \(\eta\), and hence
full ordinary tangent rank at finite parameters.
The prescribed integer grid follows.

## Finite reduction (not a certificate)

For each fixed \(n\ge3,Y\ge2\), combine:
* the audited arbitrary-leading batch theorem when
  \(a\ge6nY+3\) and \(b\) exceeds its exact width;
* the safe projected width-tail with
  \(Y\le a+n-1\), \(a\ge2n+2\), and its minimal
  \(a=2n+1\) variant (ordinary first divisor
  rank-drop check; for \(Y=2\), \(K\ge3\) makes
  the external fixed-mark/area margin strict);
* the peeled tail theorem above for \(Y\ge a+n\).

Thus arbitrarily large widths are reduced uniformly:
for example
\[
 B(n,Y)=100(6nY+3)^2(n+Y)^2+100nY^3+n(n+1)+2Y
\]
clears all width assumptions whenever \(b>B(n,Y)\).
All remaining formats at fixed \(n,Y\) have \(b\le B(n,Y)\).
There is no inference that those finite sets are already
rank-certified. The \(n=2\) tails use the published
packet method and the independently checkable five-axis
projected packet variant, with ordinary/pencil cases as
appropriate. No unrestricted Friedland H3 claim.
