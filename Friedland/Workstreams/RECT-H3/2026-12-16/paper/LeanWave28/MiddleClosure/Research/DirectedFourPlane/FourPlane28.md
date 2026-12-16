# Four-plane repair of the slack-one class (paper proof, not Lean)

## Local theorem

Let t=4s+3≥7, a,b≥t, and 4ab≤4r+tL, L=a+b−2. For any specified injection
of the t owners into the r labels, one can choose genuine affine factor
coordinates giving full rank in the four-plane local chart. Give owner i
on both factor axes the moment v_i=(1,i,i²,i³). The four diagonal directions
are available in each of the t head diagonal cells; each unequal head cell
already has its two endpoint moments; a strip cell has the moment at its
head endpoint. Exterior products at labels not used as owners supply
ordinary rank-one supports tensored with arbitrary vectors in C⁴.

A cell with two endpoint moments has quotient C⁴/span(v_i,v_j).
A cell with one endpoint moment has quotient C⁴/span(v_i).
Any four distinct v_i are independent.

## Head by a 7-core and an even number of pairs

Use the first 7 owners as one core and partition the other 4(s−1) owners
into pairs. In the core, for each of the 42 unequal cells (i,j), quotient
by the two endpoint moments via the linear functionals with coefficient
vectors (ij,−i−j,1,0) and (0,ij,−i−j,1). They are independent, annihilate
both endpoint moments and span the dual of the two-dimensional quotient.
At nodes 0,…,6 the 21 explicit 0/1 exterior products listed in
FourCornerCert28.py give the 84×84 matrix with determinant 32 mod 101.
This determinant certifies the same integer matrix is nonsingular over
C; it is only a fixed-size corner check.

For disjoint sets of m row and two column owners, with m=2 or 7, take
m exterior labels. Denote a primitive m-th root by ζ and assign label ℓ
row weights ζ^(iℓ) and column weights (1,ζ^ℓ). On the first column, the m
values W_i are arbitrary in C⁴: the coefficient matrix is the invertible
Fourier matrix. The second column values are W_(i+1), with cyclic row
indices. If the quotient image of these m exterior labels is zero, for
each i its W_i lies in span(v_i,v_col1) ∩ span(v_(i−1),v_col2). These four
owner moments are distinct and independent, so all W_i=0. The source and
target dimensions are both 4m; this is a bijection. Use this for every
ordered pair of distinct paired groups (m=2), every core-to-pair block
(m=7), and the transposed blocks.

Pair the remaining 2(s−1) groups of size two. In a pair of such groups, a
product supported on the sources and targets of one chosen arc from
each group covers both arcs modulo the already solved cross-cells:
the two quotient kernels in C⁴ from their disjoint endpoints are
complementary. A second product handles the reverse two arcs. This
uses exactly one exterior product for two unequal head cells overall,
therefore t(t−1)/2 products, filling all head coordinates.

## Both exterior strips

Outside–outside cells each have an individual exterior product. In each
remaining strip (a fixed exterior column or row), select three leftover
head owners and partition the t−3 others into quadruples. For a quadruple
use three genuine products with a 4×3 coefficient matrix which has rank
3 and whose unique left null vector has all coordinates nonzero. If the
four output vectors vanish in their one-owner quotients, then they are
multiples of four independent owner moments. The all-nonzero weighted
relation forces each multiple to vanish. Hence the projected map on
the 12-dimensional quotient is onto.

For the three leftover cells in each strip, use two products with the
same property for a 3×2 coefficient matrix. Their eight-dimensional
image is injective on the three one-owner quotients (combined dimension
nine), by the identical moment independence argument. The single
remaining scalar is the weighted sum of their evaluations using the
nonzero linear functional annihilating the three owners. Choose an exterior coefficient matrix whose column sums are zero, e.g.
rows (1,0),(0,1),(−1,−1), so the left null has all entries one.

Divide all exterior strips, including both orientations, into groups of
at most four. For each group choose four distinguished owner positions;
for its up-to-four strips choose distinct triples obtained by omitting
one distinguished owner. Their annihilating functionals are independent:
evaluate at the four owner moments. Use one extra label with its x factor
supported on all distinguished head rows with coefficient one, together
with all exterior rows of the group, and its y factor supported on the
same distinguished head columns plus the exterior columns of the group.
The head–head and outside–outside supports are known. On the remaining
strip quotients this one genuine product gives precisely their
independent annihilating functionals, hence fills all the residuals.

With d=a−t,f=b−t, the head products cost t(t−1)/2, and the strip products
cost (3s+2)(d+f)+ceil((d+f)/4)=ceil(3t(d+f)/4). Together with df
outside products and t owners, this gives exactly ceil((4ab−tL)/4)
total labels. Thus the local budget is sufficient with no exterior
rounding assumption.

## Global consequence and precise residual

Let q=3s+2≥5,a≤b,c≠1, q≤a, and
3ab≤3r+qL, cq≤3r. The mod-two three-plane local proof of ModTwo28
already yields unpadded global GridSpan when c≠1 mod 3 or
3r−cq≥4. If c=3k+1 and 3r−cq=1, use k−1 three-plane charts with q
owners each and ONE four-plane chart with t=4s+3. They cost exactly
(k−1)q+(4s+3)=(cq+1)/3=r owners. The four-plane local inequality
4ab≤4r+tL follows from 3ab≤3r+qL because 3t>4q. The marks for the
local charts are fixed at disjoint actual owners, while the other
factors vary over the same gamma coordinates; each successful chart
imposes a nonvanishing minor. The product of those minors is nonzero
over C, so there is a single specialization satisfying them all.
This is exactly the standard heterogeneous simultaneous-specialization
bridge; there is no anonymous rank allocation.

In particular the slack-one class is covered whenever 4s+3≤a.
The case 4s+3>a (unless q−1 already meets the local three-plane budget)
remains open for this construction. Formats for which no q meets the
initial inequalities are not included. This is not formal Lean or
an unconditional whole H3 proof.
