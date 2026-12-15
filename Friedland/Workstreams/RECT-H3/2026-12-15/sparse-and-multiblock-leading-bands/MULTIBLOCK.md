# Multi-block peel at four targets: a genuinely negative doubly-unbounded family

**M.** Independently audited (including the medium-width gate and former-low deficits). For every integer n≥40,
strict H3 has the literal full tangent rank and integer-grid witness at
a=2n+1, b=4n², c=b+1. This family is not in the fixed-band width cutoff:
the leading term and offset both grow, and the ordinary two-row packet
construction does not fit its four-target bins. This is not a proof of
unrestricted H3.

Use the projected leading-peeled proof with its corrected low probe, the
only new ingredient being a true simultaneous peel into arbitrary
label blocks. The following checks certify all uses of that proof.

## Arithmetic and the actual peel

Let g=floor((n²−n)/(4n+1)). The critical deficiency is E=nL+Y,
with Y=n²+g and L=4n²+2n−1, since a b L/(c+L)−nL
equals n²+(n²−n)/(4n+1). Then
K=r−nc=2n²−Y; u=4; v=L−4Y=2n−1−4g; and j=c−4K=4g+1.
In particular n−1<v≤n+7 and Y−v>v+2. Put δ=Y−v and
V=ceil(v/2). There are j bins of four receivers (signed
deficiency δ) and K−j bins of three (surplus v).
Critical σ≥0 gives j δ≤(K−j)v. As usual send exactly
floor(δ/2) units of two to each high bin, at most V units from
each low bin; a low donor exhausted to V may have deficiency one.
Use greedy consecutive interval packing. Because the high demand
floor(δ/2) is at least V, each low bin serves at most two high bins.

Any assigned positive m≤V units are a sum of triangular integers
h(h−1)/2: take largest such h, then use m−h(h−1)/2<h unit-sized
triangles, each of block size two. The total number of labels used
is at most 3h−2≤3 sqrt(2m)+3. Over at most two assignments of total
≤V the label count is at most 6 sqrt(V)+6≤n for n≥40.
Use just one ordinary n-donor in each used low bin, partitioning
its owned labels into these disjoint subsets. For each subset j set
its label weights to a common dominant low term η^(−d_j)e_L plus
pairwise distinct bounded terms ξ_i e_(H_j), where d_j are distinct
positive integers and e_(H_j) is its assigned high recipient.
Give remaining singleton labels distinct exponents in their low
weights too. The actual cross-cell derivative is the raw rank-one
cross times the difference of its two labelled weights. Intrablock
crosses go exactly to the assigned high recipient; each interblock
cross, after division by its dominant weight, goes low as η→0.
These rescalings are invertible for η≠0. Thus this partial transfer
is an actual first derivative, not a free independent routing
assumption.

Direct all incoming subblocks to one recipient in each high bin.
Its multiplicity is v or v+1, the other three have Y. A used low
bin's old successor has multiplicity at most Y+v+1, other two
unchanged. Thus all positive deficiencies are one, and each bin
has unchanged receivers. After reallocation the normal count is
t≤L−Y+1 in each bin; the corrected external low probe selects only
s_probe of the external receiver's Y available forms, so its total
selection is L−Y. The exact same generic low-to-high coupling and
common first-derivative scale as in the leading-peeled proof apply.

## Geometric sizes and projection checks

In any local inverse witness (including a low probe), the number f
of fixed labels is ≤Y+7n+1: four n-targets, s=n+1 source,
at most δ peeled labels since h≤h(h−1) per moved block, and up to
two external n-groups. In particular f+1<b. Fix all these marked
second vectors independently, and generic first vectors. Even
after deleting an owner, source or tested factor line, the surviving
structured block second spaces and singleton radials are therefore
on independent axes, individually in their correct quotients.

After quotienting an n-owner, the original full or partial
predecessor n-grid has independent first span dimension n.
An incoming h-grid (used only in the unique high receiver) has its
own independent first span, h≤sqrt(n+8)+1<n, and its own second block.
The large source's s×s evaluation grid uses disjoint second axes
and its own independent s first directions. None of these first
spaces needs to be jointly direct. Projection by a generic independent
test line keeps each remaining first block independent separately;
at a predecessor test pivot the affected block loses that labelled
line and at most the 2(n−1) usual cross conditions on gradient
freedom. Each tested pivot has at most one same-bin exceptional
successor: all peeled donor blocks are outgoing from other bins,
and the external low probe is chosen unchanged, with separate
owner and predecessor groups.

The first-axis cap arguments become direct: in the owner quotient
a rank-one combination using two structured second blocks requires
their common first line, and at distinct atom seconds a singleton
requires its own first line. Here all fixed second marked vectors
are already independent, so no mixed rank-one scatter term beyond
these necessities is possible. Hence at ordinary x each section
system's evaluation is the annihilator of its owner n seconds.
Only the owner's full or partial original pred n-grid cap can be a
divisor (a=2n+1). Every incoming h-grid and every mixed interblock
cap has codimension at least two. At a generic point of that divisor
the affected image has codimension at most 2n in B; at most two
systems share a labelled owner+predecessor hyperplane. Any pair of
ordinary systems gives full B*, so t<b−1 and the relation incidence
give codimension at least two in the ordinary locus. On a divisor
the only other relations involve at most two affected and one
ordinary families, of size ≤3(Y+v+1)−1<b−2n. Thus the moving row
kernel is an integral projective bundle with exact span by
pole-free degree-zero rational coefficients, including the corrected
low probe and the high pencil. No full zero-scheme normality is
assumed.

The smallest conditional gradient space has dimension ≥L−4n+2;
any two ordinary family gradient spaces span full, and
2(Y+v+1)≤L−4n+2, so repeated Hall applies at all receiving, source
and extension pivots. All source s(s−1) true off-diagonal cells are
freely assignable per selected section by second separation, with
the usual distinct fixed mover weights. The high tests still have
more than s(s−1) fixed sections even after excluding the one varied
receiver; the low-probe test has them among its ordinary bin
sections. (The high total is ≥3Y+v and a single receiver multiplicity
≤Y+v+1; a low already has 3Y ordinary prior to adding anything.)
Also L≥Y+s(s−1). Homogeneous source remaining radial equations
are independent after its axes are projected, by the same marked
second-support argument. This verifies the reverse count and the
initial full source rank.

For any current one-deficit bin (possibly a depleted former low),
t=L−Y+1≥3Y+v. Its homogeneous H0
base, after its source axes quotient, consists only of ordinary
singleton atoms since marked seconds are independent. Remove
their lifted first caps and its own first cap from the dominant
integral moving component. Its remaining base would have y in
the source second projective n-space; the t section constraints
are independent coefficient tests at each ordinary such (x,y),
costing more than a−1+n=3n first/second parameters. Thus that
residual base is empty on the open. Two H0 gradients are free
beyond the t ordinary selected ones by Hall (their individual
dimension is L−2s, and t+2≤L), and the conditioned row tuples
can still have full row rank by the sum of two ordinary family
images on y^⊥. The high pencil sampling and genuine low-to-high
rank argument are now exactly the already audited projected
leading packet proof with corrected low probe. A finite η gives
actual rank via the nonzero limit minor. This finishes this
family, not the entire doubly-unbounded corner.


## General high-leading numerical form

The same M proof works in a strict band E=nL+Y, n≥3, Y≥a+n,
for overflow L=Yu+v, c=Ku+j (j>0), assuming
\[
\begin{gathered}
u\ge3,\quad
\left\lfloor (Y-v)/2\right\rfloor\ge \left\lceil v/2\right\rceil,\quad
6\sqrt{\lceil v/2\rceil}+6\le n,\\
b\ge nu+(n+1)+Y+2n+2,\qquad
b-2n\ge3(Y+v+1),\\
L-4n+2\ge 2(Y+v+1),\qquad
L-2(n+1)\ge Y+v+3,\\
L-Y+1>a-1+n,\qquad
L-Y-(Y+v+1)\ge n(n+1).
\end{gathered}
\]
No extra P≥2K gate is needed: u≥3 already gives each low bin u−1≥2
receivers, with one internal cycle and at least one unchanged receiver
after using at most one donor. In each former high bin u receivers get
at most one updated normal (all incoming blocks in one), with the others
unchanged. At most nu+(n+1)+Y+2n fixed labels occur in a witness, so
the b gate gives distinct literal second directions and one spare for
a generic projected test line. The first numerical gates prevent a
single low interval from meeting more than two successive high
intervals and make the ordinary n-label partition fit. All peeled
blocks have fewer than n labels as their total ≤n and
h≤sqrt(2 ceil(v/2))+1<n, so their first caps are never divisorial.
The high pencil excluding its varied receiver, and the unvaried
part of a low probe (before external sections are added), retain
at least n(n+1) sections for the full compatibility. For a current deficit
bin (including a depleted former low) t=L-Y+1 and t+2≤L since Y≥3. The Hall inequalities and divisor
bounds are precisely those in the preceding proof. This larger
theorem remains numerical in u,v,n,Y and does not treat extremely
large remainders with v comparable to Y unless n also compensates.


## Sharper general medium-width gate (multiple donors per low bin)

Retain strict E=nL+Y, n≥3, Y≥a+n, u≥3, and overflow c=Ku+j (j>0),
L=Yu+v. Put δ=Y-v, D=floor(δ/2), and V=ceil(jD/(K-j)).
The exact capacity inequality implies V≤ceil(v/2) and K-j>0.
If D=0 there are no packets and no packet-size condition to check.
Otherwise, set C=ceil(V/D)+1. Either of the following two explicit
packing conditions suffices:
\[
 V\le (u-2)\lfloor n/2\rfloor,\qquad\text{or}\qquad
 \min\left(2V,\ \frac{2V}{h_0-1}
 +\min\{3h_0 C,\ 3\sqrt{2 V C}+3C\}\right)
 \le (u-2)(n-h_0+1)
\]
for any integer 2≤h_0≤n-1.
No comparison δ≥v is required. Impose the geometry checks
\[
\begin{gathered}
 b\ge nu+(n+1)+Y+1,\qquad
 L-4n+2\ge2Y+2V,\\
 (u-2)Y+v\ge n(n+1),\\
 a>2n+1\quad\text{or}\quad
 b-2n\ge\min\{\,L-Y+1,\ 3Y+2V\,\}.
\end{gathered}
\]
These conditions imply actual full tangent rank, independently of
parity/slack and without b growing superlinearly in either n or Y.
Only the first a>2n+1 branch drops the divisorial exceptional test.

**Packing proof.** Give each low bin an interval of V units
(using possibly only part or none of the last ones), then distribute
j consecutive demand intervals of length D arithmetically. A low
consumes no more than V units and meets at most C high bins.
If the first packing test holds use all size-two blocks and divide
them among at most u−2 available low n-donors. For the second, write
each amount m as floor(m/H0) units of H0=binom(h0,2) plus a remainder
r<H0. Use one h0-block for each such large unit. A positive r is
filled with its largest triangular h(h−1)/2≤r and at most h−1 size-two
blocks. Their total label size is at most 3h−2≤3h0, and also at most
3 sqrt(2m)+3. Across ≤C instructions and ≤V units, the geometric-mean
bound gives total packing size at most
2V/(h0−1)+min(3h0 C,3 sqrt(2VC)+3C).
Alternatively all size-two labels cost ≤2V. Pack the resulting
blocks of size ≤h0 greedily into existing n-label donors. A donor
closed because the next block would not fit has used at least
n−h0+1 labels. The displayed total therefore fits u−2 donors.
Use the genuine hierarchy δ weights from the hard-ray proof, with
a separate dominant low exponent for each subset or leftover
singleton in each donor. Each low bin still has at least one
unchanged receiver, and all incoming packets go to the same
one recipient in each high bin, leaving all its other receivers
unchanged. Normal dimensions remain positive: y_high=v or v+1,
y_low up to Y+2V, and Y elsewhere. The total positive deficiency
is still only in one-dimensional bin cokernels and is covered by
total spare slack by σ≥0.

**Projected geometry.** Fixed labels f≤nu+(n+1)+Y at a high
source because a moved block of h costs h(h−1) actual rows and
h≤h(h−1); at a low probe f≤(u−1)n+(n+1)+2n, within the same bound.
There is therefore a spare independent second direction at every
inverse test. Just as for the hard ray, first block spans only
need separate independence; all the second supports are direct.
The arbitrary number of peeled grids causes no new divisor
because each h0<n and any rank-one mixture belongs to intersections
of their first caps. At a generic pred divisor at most two systems
are exceptional; their images still have dimension at least
b−2n. Any relation with at most one ordinary system uses ≤3Y+2V
coefficient coordinates: high families never exceed Y, and the
total increment across all low families is ≤2V; the external
probe count is ≤Y. The relation also uses at most t≤L−Y+1
coordinates. This is precisely the min in the divisor gate.
On all ordinary first classes, two distinct owner families
give full second row space, and the singleton case is harmless
as Y+2V≤2Y and b≥L-a+2≥(u−1)Y+n+2 by Y≥a+n,
so b−n≥2Y+2. The principal component, Hartogs exact span,
and corrected low probe follow without further width assumptions.

At a test pivot at most one exceptional successor is seen in
its bin even with multiple sending donors; donor labels affect
only their own low successor and at most one external high
recipient, and the probe is independently chosen unchanged.
Its gradient image has dimension at least L−4n+2, and a repeated
Hall subset using at most one ordinary and the exception has
size ≤2Y+2V. Two ordinary images sum full. Other use of Hall
extends the selected gradients by two H0 gradients in any current deficit
bin, including a depleted former low: its multiplicities are at
most Y+2V, and L−2s≥Y+2V+2 follows from the same geometry gate
L−4n+2≥2Y+2V, since Y+2n−6≥0. On such a one-deficit test t≥(u−1)Y+v>a−1+n,
so the homogeneous possible y-base is empty on the chosen open.
Compatibility at each deficit-bin pencil has ≥(u−2)Y+v sections after
discarding the unchanged varied family's Y sections, and low
compatibility has ≥(u−1)Y among its own sections. These give all
s(s−1) crossed cells, and the same gate implies L≥Y+s(s−1) for
initial source rank. All reverse, homogeneous, high-pencil and
low-probe conclusions and the actual η limiting argument
therefore follow with these broader counts.
