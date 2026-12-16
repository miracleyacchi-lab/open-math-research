# A genuine limitation of the three-discount catalogue at zero slack

**M: arithmetic obstruction to this catalogue, not a counterexample to H3.**
No Lean check is asserted here. This test helps distinguish a failing
integer allocation from a Gale obstruction.

Let a,b,c be strict H3 dimensions, put L=a+b−2, R=expected(a,b,c),
E=ab−R, and σ=RL−cE. At a common leading slope j, write G=jL−E
and H=jc−R. Suppose G>0. The three catalogue discounts are
D∈{j−1,j,j(2j−2)}. A packet of width x and discount D has price
p=jx−D, and is admitted only if the full ambient owner budget pays
ab x ≤ pL+Rx, equivalently DL≤Gx.

For any multiset of admitted packets with widths summing to c and total
price ≤R, summing gives the **exact identity**
\[
  \sum_i (Gx_i-D_iL)+L\left(R-\sum_i p_i\right)=\sigma .
\]
The two terms on the left are nonnegative. In particular at σ=0 every
individual packet has exact price, and L/gcd(G,L) divides every discount.
More generally any packet on which Gx−DL>σ is impossible, regardless of
other widths or the integer allocation, since banked rows never offset
a positive slack in another packet. This is only a restriction of the
common-slope price method and the ambient-volume test, not of all
tangent-space constructions.

Take j=2 and a≡1 (mod 6), a≥7. Set
\[
  b=(a-1)(2a-7)/2,\quad L=a+b-2,\quad E=a(2a-7)=2L-3,
  \quad c=(a-3)L/2 .
\]
These are integers, and b≥a since 2a−7≥a for a≥7 and (a−1)/2≥3.
Also (a−3)/2≥2, L>b, so c>b. The strict upper bound follows from
\[
  2(a-1)(b-1)-(a-3)L=(a+1)b-a^2+3a-4>0
\]
using b≥a and a≥7. Here ab=E(a−1)/2, so R=E(a−3)/2 and
cE=RL. In fact abc=R(L+c), proving this R is the critical rank,
not an artificially imposed owner count. These are all negative-budget
instances for t=1, since L<E<2L−2. Now G=3 and 3∤L:
2L≡a(2a−7)≡1 (mod 3). Exact price would require 3|D, while
D∈{1,2,4}. Thus not even one admitted packet from this three-discount
catalogue can be used. Varying the three width bounds, the ordering of
packets, or an exhaustive integer allocation cannot help this family.
Other seed constructions and the original H3 theorem are unaffected.

### The restriction is not tied to the chosen common slope

For the same family, gcd(E,L)=gcd(3,L)=1. At σ=0, separately
sum the necessary inequalities E x_i≤p_iL for each packet. A total
price ≤R then forces equality individually, so **every positive block
width must be a multiple of L**, even if different leading slopes are
permitted. For all direct/single seeds in the catalogue,
j≥2 and j(x−1)+1≤b imply x≤b<L. For all large-discount seeds,
2j≤a and x−2j+2≤b imply x≤b+2j−2≤b+a−3<L because a is odd.
Thus the catalogue fails regardless of slope or number of packets.

The necessary inequality actually holds for every genuine
`Piece a x b R p` with p≤R and positive axes: the p owner tangents
have dimensions at most a+b+x−2 each, and the R−p supplementary
fiber spans have dimensions at most x each. Therefore the total is at
most pL+Rx; to span abx requires E x≤pL. This equality obstruction
applies to *any* one-axis disjoint sum built with that owner/foreign-arm
interface. It says nothing about a construction with shared owner
directions across slabs, nor about blocks of actual width L or greater.
A possible next geometry target is one genuine `Piece a L b R E`;
its (a−3)/2 copies close the whole family, if such a piece is
constructed. This target is not assumed as an existing theorem.

There is also no cheaper **perfect-core** starting point for that direct
lifting method on this family. For an exact-price width x=kL with p=kE,
a balanced seed of sizes A≤a,B≤b would obey
\[
 ABx=p(A+B-2)+x(p+z).
\]
After reducing the fraction p/x=E/L, coprimality forces L|(A+B−2).
With A,B≥3 this gives A+B−2=L and hence A=a,B=b. The verbatim
perfect-core argument on a proper rectangle cannot create the base
`Piece` by increasing A or B. This does not rule out other lifting
arguments with nonperfect seeds or rerouted arms.
