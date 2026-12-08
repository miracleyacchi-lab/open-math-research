# Staircase packet capacity and its actual collision consequence

2026-12-08 JST. The general universal partition criterion below is an
existing theorem of Arora, Dwivedi, and Tripathi, cited precisely in
Section 1. The present continuation specializes it to collision
staircases, eliminates its weight-by-weight tests, gives exact capacity
for a broad range of cluster sizes, and applies the result to the
retained actual graph-tag collision theorem. No novelty claim is made
for the general distributability theorem.

## 1. The known exact universal criterion

For an integer G>=1 and positive integer packet weights `a_1<=...<=a_n`, put
`S=sum_i a_i`. Say that the multiset is **G-distributable** if every
tuple of nonnegative integers `(w_1,...,w_G)` with sum S can be obtained
by partitioning the actual packet labels into G groups with these exact
weight sums. Empty groups are allowed; packets cannot be split.

This is Definition 4 of:

Ishan Arora, Srashti Dwivedi, Amitabha Tripathi, *Improved Two-Colour
Rado Numbers for Linear Equations with Certain Coefficients*,
The Electronic Journal of Combinatorics 32(4) (2025), #P4.63,
DOI [10.37236/13596](https://doi.org/10.37236/13596).
[Primary PDF](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p63/pdf/).
Definition 4 is on printed p.4; Proposition 6 is on printed p.5.
The original PDF, including the statement, was checked directly.

Proposition 6 states the exact criterion `a_j<=ceil(s_j/G)`, where
`s_j=sum_{i<=j}a_i`. Since all quantities are integral, this is
equivalent to

\[
\boxed{\sum_{i<j}a_i\ \ge\ (G-1)(a_j-1)
\quad\text{for every }j.}\tag{1}
\]

Indeed, `a_j<=ceil(s_j/G)` is equivalent to
`s_j>G(a_j-1)`, and thus to (1). The empty multiset, of total zero,
is distributable for every G. For G=1 every multiset works.

For a self-contained application we record a short proof that also
treats the possible negative last demand in a naive obstruction tuple.

**Sufficiency and deterministic allocation.** Start with any capacities
`w_1,...,w_G` of sum S. Process the packets in descending order, always
placing the current packet in any bin whose remaining capacity is at
least its weight. When the current packet has weight `a_j`, all packets
of indices at most j remain, so the total remaining capacity is

\[
a_j+\sum_{i<j}a_i
\ge a_j+(G-1)(a_j-1)
=G(a_j-1)+1.
\]

If no bin could fit it, every remaining capacity would be at most
`a_j-1`, contradicting that total. Every placement is therefore
possible. At termination all capacities are zero. This is a greedy
construction with no backtracking or allocation search.

**Necessity.** Suppose (1) fails. It suffices to consider the first
occurrence of a weight b, because later occurrences have larger
prefix sums. Let L be the total weight of all packets smaller than b;
then `L<(G-1)(b-1)`. If `S>=(G-1)(b-1)`, demand `b-1` in each of
G-1 bins and put the remaining nonnegative demand in the last bin.
Only packets below b can fill the first bins, and their total L is
too small. If `S<(G-1)(b-1)`, distribute S among G bins with each
demand at most `b-1`; this is possible because their total capacity
`G(b-1)` exceeds S. A packet of size b fits in none of them. Thus
G-distributability fails in both cases. This proves (1).

The criterion is necessary for the universal quantifier over *all*
demand tuples of total S. It is not a necessary criterion for an
individual demand tuple.

## 2. Exact universal capacity of a family of staircases

A collision cluster of size k supplies one packet of each size
`1,...,k-1`. Write its height as `h=k-1`. Ignore height-zero clusters
(singletons) in this combinatorial calculation, without removing their
own points from the geometric accounting. Let the remaining heights be
`h_1,...,h_N>=1`, and define

\[
T_x=\frac{x(x+1)}2,\qquad
K=\max_\nu h_\nu,\qquad
C=\sum_\nu T_{h_\nu}.
\]

If N=0, set K=0 and C=0. For `1<=x<K`, put

\[
R_x=\sum_\nu T_{\min(h_\nu,x)}.
\tag{2}
\]

This is exactly the total weight of packets of size at most x.
Equivalently, if `n_b=#{nu:h_nu>=b}` is the multiplicity of weight b,
then `R_x=sum_{b=1}^x b n_b`.

**Theorem 1 (staircase specialization).** If K<=1, set `Gamma=+infinity`;
the staircase multiset is G-distributable for every G. If K>=2, its exact largest
universal receiver count is

\[
\boxed{
\Gamma=1+\left\lfloor\min_{1\le x<K}\frac{R_x}{x}\right\rfloor.
}\tag{3}
\]

In particular, it is G-distributable if and only if `G<=Gamma`.

**Proof.** For each packet size b, the first occurrence has prefix sum
`R_{b-1}`. The later occurrences give weaker inequalities in (1).
Every size `1,...,K` occurs. Size 1 imposes no condition, and the
remaining conditions are exactly `R_x>=(G-1)x` for `1<=x<K`.
Their joint integer bound is (3). When K<=1 every packet has weight 1,
or there are no packets; arbitrary integral demand tuples are then
filled directly. QED.

For K>=2 one always has `Gamma<=N+1`, since `R_1=N`. The unit packets
therefore impose an exact ceiling on *universal* recipient coverage,
even when the total packet weight C is much larger than N.

## 3. Eliminating the scan over packet sizes

Formula (3) admits one explicit candidate per distinct positive
cluster height. It requires neither enumeration of packet allocations
nor a loop up to the largest cluster size.

Let `0=d_0<d_1<...<d_r=K` be the distinct positive heights. On each
nonempty integer interval

\[
I_j=[d_{j-1}+1,\ \min(d_j,K-1)]\cap\mathbb Z
\]

define

\[
A_j=\#\{\nu:h_\nu\ge d_j\},\qquad
B_j=\sum_{h_\nu<d_j}T_{h_\nu}.
\]

For every x in that interval,

\[
R_x=A_jT_x+B_j,
\qquad
\frac{R_x}{x}=\frac{A_j(x+1)}2+\frac{B_j}{x}.
\tag{4}
\]

Let

\[
z_j=\left\lceil
\frac{\sqrt{A_j^2+8A_jB_j}-A_j}{2A_j}
\right\rceil,
\qquad
x_j=\operatorname{clip}_{I_j}(z_j).
\tag{5}
\]

Here clipping replaces a number below the interval by its left
endpoint and a number above it by its right endpoint. A_j is positive.
Equivalently, z_j is the smallest nonnegative integer with
`A_j z_j(z_j+1)>=2B_j`, so it can be evaluated with integer square
root and at most one correction, with no numerical rounding issue.

**Theorem 2 (closed evaluation).** Formula (3) is exactly

\[
\boxed{
\Gamma=1+\min_{j:I_j\ne\varnothing}
\left\lfloor\frac{A_jT_{x_j}+B_j}{x_j}\right\rfloor.
}\tag{6}
\]

**Proof.** The consecutive difference of (4) is

\[
\frac{A_j}2-\frac{B_j}{x(x+1)}.
\]

It is negative before z_j and nonnegative at and after z_j. Hence
the clipped x_j minimizes (4) on I_j. If the difference is zero,
there are two neighboring minimizers and choosing x_j remains valid.
The intervals partition `1,...,K-1`, proving (6). If B_j=0 then
z_j=0 and clipping chooses the left endpoint, as it should. QED.

This reduces a list of arbitrarily large cluster sizes to one
quadratic threshold for each distinct height. Counts of equal-height
clusters can be used directly; individual packet labels need be
expanded only when the actual assignment is wanted.

## 4. A broad class attaining the maximal possible capacity N+1

Suppose N>=1 and all nontrivial cluster heights lie in `[L,K]`, where
`1<=L<=K` and K>=2.

**Theorem 3.** If

\[
\boxed{K-1\le T_L,}\tag{7}
\]

then `Gamma=N+1`. Thus every nonnegative demand tuple on at most
N+1 receivers, of total C, is exactly realizable.

**Proof.** For `1<=x<=L`, all N clusters contribute T_x, so
`R_x/x=N(x+1)/2>=N`. For `L<x<K`, each cluster contributes at
least T_L, giving `R_x>=N T_L>=N(K-1)>=Nx`. Therefore every ratio
in (3) is at least N. At x=1 it equals N, proving the equality. QED.

Consequences for arbitrary cluster order k include:

* N clusters all of one size k>=3 have exact universal capacity N+1,
  regardless of k. Their entire supply `N binom(k,2)` is recovered.
* If all nontrivial cluster sizes differ by at most one, their exact
  capacity is again N+1 whenever some cluster has size at least 3.
* More generally, if the smallest nontrivial size is `L+1` and the
  largest is `K+1`, condition (7) permits a much wider range of sizes.
  For example, any mixture of sizes 4 through 8 has capacity N+1.
* If every nontrivial cluster is a double, all packets are ones and
  there is no finite universal receiver-count bound.

The first two conclusions are not restricted to doubles and triples.
For the non-unit cases, N+1 is optimal as a guarantee for every demand
tuple, by the unit-packet obstruction following Theorem 1.

### A sharp guarantee from cluster count alone

There is also an exact worst-case guarantee with no lower-height
or size-band assumption.

**Theorem 4 (count-only guarantee).** Fix `N>=1`, `K>=2`, and
`G>=2`. Every family of N positive heights with maximum K has a
G-distributable packet multiset if and only if

\[
\boxed{
N\ge 1+(G-1)z-T_z,\qquad z=\min(K-1,G-2).
}\tag{8}
\]

With no bound on K, the exact count-only guarantee is

\[
\boxed{N\ge 1+\binom{G-1}{2}.}\tag{9}
\]

For G=1 there is no distributability restriction. For G=2, (8) has
z=0 and requires only N>=1. For G=3, it requires N>=2, regardless
of the maximum cluster size.

**Proof.** One height equals K and all other N-1 heights are at
least 1, so for every `1<=x<K`,

\[
R_x\ge T_x+N-1.
\]

Equality holds simultaneously for all these x in the family with
heights `(K,1,...,1)`. Thus Theorem 1 proves that the exact guarantee
over all such families is

\[
N-1\ge\max_{1\le x<K}\bigl((G-1)x-T_x\bigr).
\]

The consecutive difference of the expression being maximized is
`G-x-2`. It increases up to x=G-2, has equal values at x=G-2 and
x=G-1, then decreases. Its constrained maximum is consequently at
`z=min(K-1,G-2)`. When G=2, z=0 is outside the displayed index
range, but its value zero equals that at x=1, which is in the range;
thus the same expression still gives the maximum. This proves (8).
Allowing K arbitrarily large makes the maximum `T_(G-2)`, proving
(9). The equality family proves sharpness. QED.

The sharpness here is combinatorial. A worst-case height family is
not asserted to satisfy any separately specified donor balance or
own-point conditions. In particular, those additional geometric
conditions might permit stronger count bounds in a restricted class.

## 5. Perfect and near-perfect budgets, including concentrated demand

Let `w_1,...,w_G>=0` be a specified tuple, let
`W=sum_g w_g`, and put `G_+=#{g:w_g>0}`. Demands of zero can be
ignored for assignment. They do not remove receiver blocks from the
geometric point count.

**Corollary 5.** Assume `W<=C`. If W=0 no packet need be used. If W>0
and `G_+<=Gamma`, the packets can be assigned so that receiver g
receives weight at least w_g. The assignment is obtained without
search by the descending greedy procedure.

**Proof.** Keep only the G_+ positive demands and add `C-W` to any
one of them. Their sum is now C. Theorem 1 guarantees an exact
partition for these enlarged demands, and the greedy proof of (1)
constructs it. Removing the artificial demand increase leaves the
required lower bounds. QED.

At the perfect budget W=C, this gives exact equality at every
receiver and uses every packet. At W<C, the total overfill is exactly
`C-W`; there is no additional loss depending on the maximum cluster
size. The result permits arbitrary concentration of the demands.
In particular G_+=1 always works as soon as W<=C, simply by sending
all packets to that receiver. Under (7), the general sufficient gate
reduces to

\[
\boxed{W\le C,\qquad G_+\le N+1.}\tag{10}
\]

Without a size-band assumption, Theorem 4 supplies the alternative
gate `N>=1+binom(G_+-1,2)` when G_+>=2, or its sharper version
(8) using the known maximum height. For one positive receiver there
is no cluster-count requirement beyond the total supply. Therefore
any two nontrivial collision clusters can serve arbitrary demands
on at most three receivers whenever their total demand is at most C,
regardless of their individual sizes or the concentration of demand.

The same universal criterion thus handles exact and slack budgets.
We do not assert that it characterizes universal coverage for a
fixed smaller total W<C; that is a different, potentially weaker
property.

## 6. Consequence for the actual collision theorem

Retain all hypotheses of the copied source
`sources/GRAPH_TAG_COLLISION_PACKETS.md`, section *Original collision
packet theorem*. In particular retain

* `a=3G+2D`, `r=ceil(am^2/(a+2m-2))`, `H=m^2-r`, `h=m-1`;
* the receiver own counts `m+v_g`, the stipulated range of v_g and
  m, nonnegative extra-arm counts e_g, and their exact tag demands
  `w_g=max(0,v_g-floor(3e_g/2))`;
* each donor's count `t_i<=m`, cluster partition, both source balance
  inequalities, and `C_i=sum binom(k,2)<=h*t_i-H`;
* the original total own-point count r.

Form the pooled staircase heights from **all** donor clusters and
let `C=sum_i C_i`. If Corollary 5 holds, the original r full tangents
span. At the critical r this supplies the exact generic rank by the
same dimension count used in the source theorem.

Indeed, Corollary 5 assigns every actual packet wholly to one
receiver. The source theorem allows the edges within each packet
to share a vector, allows different packets' graph edges to share
labels, and allows a receiver to receive more edges than its demand.
It then selects exactly w_g edges to apply its actual graph-tag
theorem. Hence the combinatorial assignment satisfies the source's
literal hypotheses, without an independent-normal replacement or a
new disjointness assumption. The source's irreducible-parameter open
intersection and normalized collision argument supply the actual
common factors. No change to that geometric argument is claimed here.

If all nontrivial donor clusters lie in the band (7), the packet
assignment portion of this actual theorem is therefore eliminated
by the two scalar inequalities (10). Alternatively use Theorem 4's
count-only bound with no cluster-size-band assumption. All donor feasibility, receiver
range, and total point-count hypotheses remain in force.

## 7. Scope and precise failure of a stronger interpretation

The exactness of Gamma concerns the guarantee for **every** demand
tuple of total C. Failure of `G_+<=Gamma` need not rule out the
specified demand tuple. For example, two clusters of size 3 supply
`{1,2,1,2}`, have C=6 and Gamma=3, but the four positive demands
`(2,2,1,1)` are plainly feasible. The tuple `(3,1,1,1)` is infeasible:
three unit-demand bins require three ones and only two are present.
These two tuples have the same total and the same number of positive
receivers. Thus the universal gate does not replace the exact
demand-sensitive doubles/triples gate from the source.

The continuation gives a uniform sufficient criterion for any
prescribed demand tuple, and an exact criterion for the universal
guarantee. It does not solve arbitrary fixed-demand packet packing,
optimize all donor counts or receiver parameters, remove the actual
theorem's width and anchor restrictions, or establish the entire
assigned Friedland parent. Failure of this certificate is not a
tensor-defectivity conclusion.

The general distributability theorem is already published. The
staircase formulas and their actual collision application are the
progress recorded in this continuation; no claim of priority over
all literature is made. The proofs above do not depend on numerical
experiments or a new parameter scan.
