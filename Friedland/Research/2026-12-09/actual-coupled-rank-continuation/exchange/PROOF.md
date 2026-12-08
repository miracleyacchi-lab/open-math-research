# Residual lines: two actual directions and any number of mixed labels

2026-12-09 JST. Baseline: published 65d8e20.
All spaces are over C. This continues the
[low-own theorem](../../../2026-12-08/shared-factor-first-order-completion/local/PROOF.md)
and the previous
[one-mixed-label criterion](../../../2026-12-08/shared-factor-first-order-completion/global/PROOF.md).
The companion [uniform completion proof](../gradient/PROOF.md) now proves
the canonical even-axis residual-line branch with t>=5 for any positive
mixed count. The aggregate rank needed for all formats is still not proved.

## 1. A residual line has two independent actual gradients

Let P,A,B have dimensions 2,a,b, with 2<=t<a<=b. There are t own
full labels and E external first-arm labels, one designated 0. Assume

\[
D_0=2ab-t(a+b),\qquad D_0-2E=1.
\tag{1}
\]

The generic conormal K is a line by the retained exact pair theorem.
For its nonzero generator F define

\[
g_A:P\longrightarrow y_0^\perp,\quad x\longmapsto F(x,-,z_0),
\qquad
g_B:P\longrightarrow z_0^\perp,\quad x\longmapsto F(x,y_0,-).
\tag{2}
\]

**Theorem 1.** Generically in the same actual factors, both maps in
(2) have rank two. Consequently the two-plane

\[
S=\{(g_A(x),g_B(x)):x\in P\}
\tag{3}
\]

projects injectively onto both long-factor summands. This varies the
first component of one external label; it is stronger than testing one
fixed first component on the one-dimensional K.

### An actual witness for rank g_A=2

Equation (1) implies that t and a+b are odd. Hence t>=3. Put
u=a-t and v=b-t; u,v are positive and have opposite parity.
Choose own long factors y_i=e_i,z_i=f_i for 1<=i<=t, and choose
y_0=e_*,z_0=f_* with *=t+1. Choose pairwise distinct own first
directions, with annihilator lines w_i in P*. We use the literal
normal form of the retained pair proof:

- the marked t-by-t square is zero;
- the t-by-v row strip has covector direction w_i in own row i;
- the u-by-t column strip has direction w_j in own column j;
- the u-by-v free core has two components per cell.

The distinguished radial arm kills the two components of (*,*).
Kill every other free-core cell by its coordinate radial probe.
In the row strip, reserve the three cells

\[
(1,*),\ (2,*),\ (3,*).
\tag{4}
\]

All other scalar cells can be killed in pairs by actual radial probes:

1. In column *, pair the t-3 remaining cells, which are even in number.
2. In each other unmarked column, leave one scalar cell and pair the
   remaining t-1. Thus v-1 row-strip leftovers remain.
3. In each unmarked row of the column strip, leave one scalar cell
   and pair the remaining t-1. Thus u column-strip leftovers remain.

Pairing two scalar cells in one column with distinct w_i uses
(e_i+e_j,f_alpha); its transpose handles a common row. The chosen
leftover own indices can be prescribed as 1 or 2.
If u is even and v is odd, each leftover list has even length.
Choose its indices alternately 1,2 and pair consecutive entries by
the usual cross probe. Its other two scalar cells have already been
killed. If u is odd and v is even, each list has odd length.
Pair all but one in each, leaving row-strip index 1 and column-strip
index 2. The last cross probe sees those two independent directions;
its other cells are in the zero marked square and the killed free core.
No such probe meets a reserved cell in (4).

Exactly D_0-5 scalar dimensions have now been killed after the
distinguished radial arm. This uses (D_0-5)/2 ordinary probes.
Use one final actual probe

\[
(y,z)=(e_1+e_2+e_3,f_*).
\tag{5}
\]

On the three reserved cells this is the map
(c_1,c_2,c_3) -> c_1 w_1+c_2 w_2+c_3 w_3. It has rank two, and
its kernel line has all three coordinates nonzero because any two
of the w_i are independent. The total external count is

\[
1+(D_0-5)/2+1=(D_0-1)/2=E.
\]

Thus the actual conormal is exactly a line, with generator supported
on (4). Its A-gradient map has values

\[
x\longmapsto \sum_{i=1}^{3}c_i w_i(x)e_i^*.
\tag{6}
\]

It has rank two. The B-gradient happens to vanish at this particular
witness; no simultaneous claim is made about that witness.
Transposing the construction supplies a rank-two witness for g_B.
On the constant one-dimensional kernel open, the ranks of (2) are
minor-open conditions: a kernel generator is rational on any pivot
chart, and denominators can be cleared. The actual factor space is
irreducible. Therefore the two nonempty rank-two opens and the baseline
rank open intersect. This proves Theorem 1 with all factors shared.

## 2. Exact completion formula for arbitrary mixed count k

Let the split first space be the sum of p planes P_i. The two unsplit
spaces have dimensions a,b. In each P_i put t pure full labels, and
add k>=1 mixed labels, for

\[
r=pt+k,\qquad 2\le t<a\le b.
\]

All r actual long pairs are common to every local system.
Retain all first arms and every pure label's long arms. Suppose

\[
2ab-t(a+b-2)-2r=1.
\tag{7}
\]

Every local conormal K_i is then generically a line, simultaneously.
The total baseline conormal is their direct sum, of dimension p.
Choose its generators F_i, independently of the mixed first components.

For mixed label j define

\[
W_j=y_j^\perp\oplus z_j^\perp,\quad
M_{ij}(x)F_i=(F_i(x,-,z_j),F_i(x,y_j,-)),
\]
\[
S_{ij}=\{M_{ij}(x)F_i:x\in P_i\}\subset W_j .
\tag{8}
\]

Theorem 1 applies to every (i,j). Thus each S_ij is generically a
two-plane, with both long projections injective.

The full mixed map has p source columns. Column i is

\[
v_i=(M_{ij}(x_{ij})F_i)_{j=1}^k
   \in S_i:=\bigoplus_{j=1}^k S_{ij}.
\tag{9}
\]

Every vector of S_i is attainable: the k components x_ij are separate
actual factor parameters. Choices for different i also coexist, since
a mixed point's first vector is the sum of its independently chosen
plane components. K_i does not depend on those mixed first components.

For fixed actual long and pure factors, independent representatives give
the exact pointwise maximum

\[
\max_x\operatorname{rank}\Phi
=\min_{I\subseteq\{1,\ldots,p\}}
\left(p-|I|+
 \sum_{j=1}^k\dim\sum_{i\in I}S_{ij}\right).
\tag{10}
\]

This is the same independent-representative theorem proved in the
previous one-mixed note, now applied to the actual direct sums (9).
No image space has been assigned independent generic entries.

### Exchange symmetry and concavity

On the full common-factor parameter space, permuting the p identical
pure groups and permuting the k mixed labels are automorphisms.
Consequently the generic value of dim(sum_{i in I} S_ij) depends
only on m=|I|; denote it by f(m). Intersect all finitely many
subset/receiver maximal-rank opens, so these values hold at the same
actual tuple. Submodularity gives

\[
2f(m)\ge f(m-1)+f(m+1),\qquad f(0)=0.
\tag{11}
\]

The sequence k f(m)-m is concave. Its minimum is at an endpoint.
Taking the generic value of (10) therefore proves:

**Theorem 2.** Let rho=f(p), equivalently

\[
\rho=\operatorname{rank}_{\rm gen}
[\,M_{ij}(e_{i0})F_i\ \ M_{ij}(e_{i1})F_i\,]_{i=1}^p
\tag{12}
\]

for one designated mixed label j and any plane bases. Then

\[
\boxed{\operatorname{rank}_{\rm gen}\Phi=\min(p,k\rho),\qquad
\operatorname{corank}_{\rm gen}J=[p-k\rho]_+.}
\tag{13}
\]

Here J is the original full Jacobian on this prescribed support class.
In (12), all other mixed long pairs remain in the local conormal
equations. In general rho changes when k, r or t changes.
It cannot be borrowed from a different one-mixed problem.

The two exchange symmetries are used on the full parameter space.
For an arbitrarily fixed special tuple, only the pointwise expression
(10) is asserted. Maximal minors allow the chosen mixed first vectors,
and even all their plane components, to be nonzero simultaneously.

## 3. A proved lower bound and its limits

Theorem 1 gives rho>=2, while the receiver dimension and number of
columns give rho<=min(a+b-2,2p). Therefore

\[
\boxed{\operatorname{rank}_{\rm gen}\Phi\ge\min(p,2k),\qquad
\operatorname{corank}_{\rm gen}J\le[p-2k]_+.}
\tag{14}
\]

In particular the stated support construction fills whenever 2k>=p.
If its r equals the critical expected rank, the dimension lower bound
also proves the generic-rank equality for that format. No assertion is
made that these are previously unknown generic-rank formats.

For canonical even-axis residual-line systems, the retained allocation
provides t<a and r=pt+k, so (7)--(14) apply without additional local
range hypotheses. The new exact target is

\[
\rho\ge\lceil p/k\rceil.
\tag{15}
\]

The general inequality (15) is not proved by the two-direction argument
in this file. The companion [Theorem 4](../gradient/PROOF.md) proves it
for canonical even-axis residual-line systems with t>=5, using all own
first directions and keeping the common long pairs fixed. The t=3
branch outside 2k>=p still needs another argument. In particular, k=1
requires rho>=p; individual two-plane ranks alone do not imply it.
Odd split axes with a triple residual, and local residuals of dimension
two or three, are outside the residual-line theorem.

The fixed controls accompanying this proof check the actual reserved-cell
construction and the coupled matrix formula at selected tuples. Two
critical controls, (a,b,c;t,k)=(10,11,12;7,1) and (6,15,16;5,2), also
assemble the literal full Jacobian in the newly proved branch. The
unbounded assertions in this file follow from the symbolic construction,
independent-representative theorem, and exchange symmetry above.
