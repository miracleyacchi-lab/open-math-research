# Color-separated cohort forest transport at arbitrary used width

**M.** Independently audited, including actual color restrictions and coupled forest rank. In strict rectangular H3 set E=nL+Y, n≥2,
0<Y<L, q=L−Y, s=n+1, H=s(s−1), Q=q−H, K=r−nc, P=c−K.
Assume P≥2 and q≥H. Choose integers w,d,J≥1 such that
Y≤w≤q, YP≤Kw, and
\[
d\ge\left\lceil\frac{\lceil w/Y\rceil}{n}\right\rceil.
\]
Set g=gcd(Y,w), S_*=min(P,w/g), m_*=ceil(YS_*/w),
S_0=ceil(S_*/d), and A_0=a−nS_0. The following suffice:
\[
\begin{gathered}
 2nS_*+m_*(s+Q)\le r,\qquad
 b\ge 2nS_*+m_*s+\lceil m_*/J\rceil Q,\\
 A_0\ge s(J+1),\quad A_0\ge 2n,\quad
 A_0\ge n+J,\quad A_0\ge\max(n,J)+2,\\
 a\ge 2nS_0+1,\quad dY\le b-1,\quad Y\le b-nS_0-1,
 \qquad L-2nS_0-2(n-1)\ge2Y .
\end{gathered}
\]
Then the ordinary critical tangent sum is full and the bounded
integer-grid witness follows. In particular no upper limit on w/Y
in terms of n is imposed, and one may take w=q in zero slack. The
cohort/axis gates remain, so this is not unrestricted H3.

Dependencies: genuine source-radial quotient, the published
single-color u=1 cohort anchor geometry, and the elementary forest
owned-block argument recorded below.

## 1. Colors, fixed marks, and independent structured slots

Use the same global cycle of P ordinary n-label receivers,
using the literal n(n−1) ordered crosses from each to its
successor. Each donor has s raw labels and initial local kernel
q. As before, partition the P receivers into batches of size
S≤w/g (or all P if smaller). In a batch use m=ceil(YS/w)
of the donors and cut the Y slots per receiver into donor
intervals of width w; total donors ≤K, since every full batch
has integral cost and YP≤Kw. Color the S receivers cyclically
by d colors along their batch slot order. Use only nonempty
colors; no color has more than S_0 receivers. For a fixed
coordinate index p, the receiver targets whose p-slot is owned
by one donor are consecutive in target order and number at most
ceil(w/Y), so each color contributes at most
ceil(ceil(w/Y)/d)≤n owned targets.

Fix all batch receiver groups, their external predecessor
groups (at most S), and all m donor groups. Partition donors
into cohorts of at most J, and give each cohort Q common
independent anchor seconds, and each donor its s independent
owner seconds. Retain the Q true raw anchors
x_{i,*}⊗y'_ell for each donor, where x_{i,*} is the sum of its s
raw first vectors. The first-space minors ensure independence
within each cohort and after deleting any one donor as in the
original cohort proof. The second gate separates all chosen
marked seconds except sharing exactly the Q specified cohort
anchors. There are f≤2nS+m(s+Q) fixed products, independent
by that separation and the cohort first minors.

For each nonempty color l use the form family F_l killing every
actual f fixed radial product, all n-owner axes of receivers of
color l, and every predecessor n×n grid of those receivers
unless already killed as a color-l owner. Axes/sections of
different colors are not equated. In the color-l owner quotient,
each retained predecessor uses its own independent marked second
directions, source owner cells use other marked seconds, and
cohort anchor seconds separate from all those. Each predecessor
block's first n directions and each cohort's projected first
donor spans remain independent by the same generic A_0 gates.
All donor crossed values are freely prescribable and all donor
anchor values are freely prescribable modulo their true
sum-zero, for each selected form of each color independently.
No shared eval across colors is imposed.

## 2. Integral common zero component and exact individual normals

Take Y general rows D_l from each color family and let D be the
total chosen span. The rank-one base in each color owner quotient
comes from its separate predecessor blocks, anchor-cohort
blocks, or singleton atoms at marked seconds not in a block.
Pairwise first supports are generically disjoint within each
such family, by the same A_0 gates as the single-color proof.
A center inside a cohort has first line off its own anchor
line by the direct source first span and s>1. Raw mark atoms
inside a pred grid are counted in the grid, not twice.
Thus at ordinary first x the row eval of F_l is the
annihilator of its color's second-owner span. All excluded
first caps have codimension at least two by A_0.

The second-owner spans of *different* colors are disjoint, so
two ordinary family images sum to all B*. A section-row
dependence with support on ≥2 colors costs b coefficient
equations vs at most dY−1 projective multipliers, hence codim
≥2 in the first variable. A singleton use costs ≥b−nS_0
vs Y−1; also codim≥2. Therefore the ordinary full-row-rank
first base has complement of codim at least two, and the
projective kernel bundle over it is integral. Fiber–Hartogs
(applied to D, or rational degree-zero row coefficients) gives
that its exact ambient vanishing span is D. In particular
the d_actual Y chosen rows are linearly independent.

At a receiving test label in color l, its actual tangent is
killed by chosen D_l. For any other color, prescribed restriction
at this pivot freely ranges over the expected gradient space
of dimension L−2nS_color, by projecting its single test lines
and retaining the literal predecessor, cohort anchor and
scattered marked second supports. If the test label belongs
to a predecessor group into this other color, at most 2(n−1)
additional restriction coordinates are lost, the crossed
directions through that tested predecessor label. There is at
most one such exceptional other color, since the global
ordinary-receiver predecessor permutation has a unique successor.
After fixing these forced restriction coordinates, the other
projected constraints still lie on independent block second
supports, and are independently fillable by the A_0 minors.
Any two ordinary restriction spaces span the full test
gradient space, because their owner supports and the tested
line are independent in each projective factor (a≥2nS_0+1,
and the second axes are separated). Hall–Rado gives independent
restrictions of all other colors' chosen rows: subsets with
two ordinary colors span full, and all other subsets have
at most 2Y rows versus the lower bound L−2nS_0−2(n−1).
Therefore D meets the actual fixed pure space S_target
exactly in D_l. Here S_target itself uses only this receiver's
own n arms, its one predecessor grid and the fixed radials;
it has dimension r−f+Y by the original literal second count.

At a stationary test pivot in any source no color is
exceptional. Its owner/other second directions are disjoint
from the receiver axes, and the same projected block argument
and Hall show all d_actual Y forms restrict independently
there. Consequently D meets the homogeneous annihilator of
that source trivially. Remove the tested source's s
axes: its own s centers and Q anchors already vanish and
the other f−s−Q radial products are independent by the
leave-one-donor-out cohort conditions. Thus the homogeneous
form space has exact dimension r−f, using Q=q−H.
The same r−f generic free marked products on the integral
common zero component cut every S_target to its exact D_l
and simultaneously kill all homogeneous sources. All claims
are finite open intersections, by the exact span and each
specified intersection dimension just proved.

## 3. Coupled literal source outputs across colors

At each donor choose independent generic move weight tuples
for all touched recipients, with every ≤n subset independent
modulo constants (finite compatible rank opens). Among q'≤w
used slots choose max(0,q'−Q) for cross tests. For each ordered
color and coordinate index p, at most n of its slots are owned
by this donor. Assign distinct literal directed crosses to
each chosen (color,p) block as a forest, by the elementary forest distribution argument below.
For the chosen cells prescribe their target basis evaluation
rows to vanish on all colors/indices other than the designated
color,p. The forest's weight-difference coefficient matrix on
its cross-owned targets is invertible generically. For an
anchor assigned to a given color,p, make its eval row the
desired unit on the owned targets of that color,p, with no
condition on unowned targets of that color,p; set all other
color/index evals zero. This is feasible from the independent
target weight tuples modulo constants on each ≤n owned set and
the actual independent anchor values from §1.

Fix a color,p. The invertible full owned matrix per donor has
anchor identity rows on anchor-owned columns (zero on other
owned) and an invertible forest-cross block on cross-owned
columns. Every owned variable depends only on unowned boundary
targets of this donor, at most two as its interval has width
w≥Y. If both boundaries are owned they vanish directly; if only
one is owned it can depend only on the opposite unowned one.
If neither is owned no additional boundary equation results.
Neighboring donor intervals share at most one target, so these
boundary dependencies form a directed subgraph of a path, with
no opposing edges. All boundaries, hence interiors, vanish.
This is true for every color,p, so all actual receiver forms
vanish. Homogeneous source elimination then kills the remaining
extensions. This raw rank-open per batch is nonempty and
open in the common actual raw parameter space. The intersection
over batches gives a nonzero genuine first-derivative minor and
full original tangent rank, followed by the bounded grid.

## Perfect fractional ratio examples past q>nY

Fix positive coprime integers p0,q0 with q0≥p0. For fixed n
allow any ratio q0/p0, including arbitrary values >n. Let
Y=p0 d0,q=q0 d0,w=q, L=(p0+q0)d0 on an infinite arithmetic
progression of d0. Take d≥ceil(ceil(q0/p0)/n),
S_*=q0,m_*=p0 and J=p0; assume a is fixed sufficiently large
for the first-axis gates and a>2(n+p0/(p0+q0)).
As in the original perfect-ray formula let
D0=n(p0+q0)+p0, b=L−a+2,
r=[a(p0+q0)−D0]d0−a(a−2), c=(p0+q0)r/D0.
Choose d0 in the nonempty lattice progression D0|r.
For sufficiently large d0 the actual critical equality has
σ=0 and strict c bounds; P=q0 r/D0 and K=p0 r/D0.
The second gate costs q0 d0+O(1), less than b for large d0.
The total chosen sections d p0 d0<b whenever d p0<p0+q0;
indeed d=ceil(ceil(q0/p0)/n)≤ceil(q0/p0) gives
d p0≤q0+p0−1. The gradient gate
L−2nS_0−2(n−1)≥2Y holds for q0>p0 by positive linear margin;
the equality q0=p0=1 is handled by previous one-color variants.
All fixed-mark counts grow at most p0q0 d0; to ensure f≤r
it suffices to choose a still larger, e.g.
a(p0+q0)−D0>p0q0. These are true generic tangent families,
including the genuinely fractional region q0>n p0 where the
single-color shared D output has insufficient dimension.


## Elementary exact forest distribution used above

The \(H=s(s-1)\) ordered cross labels form the multigraph of two
parallel edges per unordered pair. Partition them initially into
\(s\) directed outgoing stars of size \(n=s-1\). Given any requested
forest sizes between \(0\) and \(n\), summing at most \(H\), pad their
list with dummy classes of size at most \(n\) totaling the difference,
and pad the initial list with empty forests. Sort both size lists.
The initial \(s\) sizes \(n\) majorize the requested list. If they
differ, take the first excess and the next first deficiency in the
sorted current and target lists. The larger size is at least two
more than the smaller. Some edge in the larger forest can join
different components of the smaller forest: if all stayed inside
the smaller forest's components, the maximum possible number of
edges in the larger forest would be at most the smaller size.
Transfer that edge. The first sorted prefix affected had
positive excess, and all prefixes through the first deficiency
had excess at least one; the transfer and re-sorting preserve
majorization. The sum of squares strictly decreases. Termination
gives the requested sizes, and the dummy forests can be discarded.

Each forest's edge incidences are linearly independent even in
the one linear sum-zero source hyperplane. Thus, on any prescribed
subset of \(k\le n\) owned cross variables, the \(k\) weight-difference
entries of each column range independently in those \(k\) rows.
One can witness an invertible minor there; common generic weight
choices satisfy all finitely many forest-minor, anchor-pattern and
nonzero-difference opens. No joint independence of a pair and
its reverse within one forest is assumed.
