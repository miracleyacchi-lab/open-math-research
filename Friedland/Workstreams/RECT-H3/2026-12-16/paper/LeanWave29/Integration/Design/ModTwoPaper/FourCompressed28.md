# Compressed four-plane repair: no first-axis fit gate in the large long class

**Status:** paper-level general argument, exact fixed local matrix replays;
not Lean or a full proof of rectangular H3. The paper combines with
ModTwo28.md and FourPlane28.md.

## Compressed local theorem

Let t=4s+3 with s≥4, a=t−D≥3s+2 with D>0, b≥t, and
L=a+b−2. A genuine local four-plane owner chart exists with any prescribed
injection of its t owners when

    4ab + 2D + 5 ≤ 4r + tL.

Here x-owner coordinates may coincide in pairs. Give the t owners distinct
column coordinates and fourth-order moment vectors v_i=(1,x_i,x_i²,x_i³).
Give a distinct row to each singleton and each pair of colliding owners.
There are t−2D singleton rows and D rows with two owners. A head cell with
its own column owner is full by radial motion. Other head cells have two
owner moment directions in a singleton row and three in a double row.

### Head, cases by parity of D

For even D, keep the 7-core of FourPlane28.md. The other 4s−4 owners have
paired groups. Make D groups each a double row and keep the remaining
even number of groups as ordinary two singleton rows. For odd D use
a different core: 11 column owners, 10 rows, with one double row and
nine singleton rows. Among the remaining 4s−8 owners, make D−1
paired groups double rows and keep the remaining even number of groups
as ordinary singleton-row pairs. These decompositions exist because
D≤s+1≤2s−3 for s≥4.

The uncompressed head core and the singleton-row blocks use the Fourier
and pair combination proof from FourPlane28.md. In the odd core there
are 189 residual scalars: 9 rows each supplying ten two-moment cells,
and the double row supplying nine three-moment cells. At eleven distinct
test moment nodes 0,…,10, the listed 48 integer exterior products have
rank 189 mod 101. This costs 3 units beyond the residual dimension.
For the block from the odd core's rows to far owner columns, group
the latter into quartets. The quotient dimension of each block is
(9×2+1)×4=76; the 19 products in FourCompressedCert28.py give rank
76 mod 101 for disjoint moment nodes 0,…,14. Reverse blocks from
ordinary singleton pairs use the transpose of the 11-by-2 Fourier
construction, since the column owner nodes themselves remain distinct.

The double rows outside the core occur in an even number. Group them
in twos. For one such group, call their owner pairs I,J. For any pair
of column owners disjoint from I∪J, one product with ones on both rows
and both columns covers its four scalar residuals: the two annihilators
in the first row span Ann(span v_I) and the other two span
Ann(span v_J). These spaces are complementary by four-moment
independence. On columns I∪J, one product supported on the two rows
and all four columns covers the four cross residuals by the same
annihilator argument; the four own-column cells are already full.
Pair the other t−4 columns except for one singleton.

For two groups of double rows, choose distinct singleton columns from
the core, one for each group, and jointly fill their four remaining
scalar residuals with one product supported on the four rows and the
two singleton columns. The unwanted cross-cells are already full.
The four degree-three annihilator polynomials are independent on a
nonempty open condition: with endpoint pairs (0,1),(2,3), col 8, and
(4,5),(6,7), col 9, their determinant is −1260 (53 mod 101).
If one double-row group is left over, one product supported on just
its two rows and remaining column fills the last two residual scalars,
costing 2 units. Both core/cross finite witnesses and all these local
four-form determinants hold simultaneously: their polynomials in
the owner nodes are individually nonzero. Their product and the
product of all pairwise node differences are nonzero over C. Thus a
single choice of moments meets every chart condition. This argument
does not infer that individually selected numeric values coincide.

Consequently the head uses exactly its residual dimension plus at
most 5 units, measured in units of one third-axis direction rather
than one label. More explicitly, its H residual scalars satisfy

    H = 2t(t−1) − D(3t−2)

and the head uses (H+e)/4 exterior products with 0≤e≤5
(e is 0/2 if D even, 3/5 if D odd).

### Exterior columns

There are no exterior rows because a=t−D. In any exterior column, group
the double rows into pairs, each pair solved by one product using the
complementary pair-owner planes. If D is odd, first take one double
row and two singleton rows: two genuine products suffice with a
3-by-2 coefficient matrix of rank 2 and all-nonzero left null vector.
A kernel combination would impose a nontrivial linear relation among
four distinct owner moment nodes (the two of the double row and the
two singled-out nodes), so the 8-dimensional residual image is full.

The remaining singles occur 3 mod 4 in both cases. Group into
quadruples plus a last triple and use FourPlane28.md. For each group of
up to four exterior columns, choose cyclically different triples
among four distinguished singleton nodes and then choose the two
mixed-block singleton nodes outside the triple when needed. There are
at least five singleton rows in the odd case. The remaining four
(or fewer) scalar forms are independent. One true product completes
them. This fills exactly the exterior columns using
ceil((b−t)(3t−4D)/4) products.

The t owner labels, head residual and all exterior column quotients
have total scaled size

    4t + H + (b−t)(3t−4D) = 4ab−tL+2D.

Payout e≤5 plus strip rounding thus fits the displayed budget because
4r−4t−H−e is a multiple of four. This verifies actual tangent rows,
not merely an integer sum.

## Arbitrary long-axis slack-one inputs with q≥20

Assume a≤b, c≥L+3, r=ceil(abc/(L+c)), q=3s+2≥20, q≤a,
3ab≤3r+qL and 3r−cq=1, c≡1 mod3. Put t=4s+3 and
δ=3r+qL−3ab≥0. It follows from r being the ceiling that

    q(L+c) < 3ab + 2(L+c)/c ≤ 3ab+4.

First b≥t. If b≤4s+2, then 3ab≤(3b/2)(a+b)≤(2q−1)(a+b),
because a≤b and 3b/2≤2q−1. But c≥L+3 implies
q(L+c)≥2q(a+b)−q, so these inequalities would give a+b<q+4,
contradicting a+b≥2q. If a≥t, use FourPlane28 directly.

Otherwise let k=a−q≥0 and D=t−a=s+1−k. Using the same critical-rank
inequality,

    b(3a−2q)>2q a−q−4.

On the other hand
    (2q−4k−2)(q+3k)=2q a−12k²−2q−6k <2q a−q−4.
Hence b≥2q−4k−1 (trivially if this lower bound is negative). Therefore
L≥3q−3k−3=9s+3−3k≥6D+15, since s≥6. Finally

    3(4r+tL−4ab)=L+4δ≥6D+15,

which is the compressed chart budget. Mix this one four-plane chart
with (c−4)/3 three-plane charts with q owners. The owner labels cost
exactly r as in FourPlane28.md, and the nonempty open conditions on the
genuine local factors meet simultaneously.

Thus for long c≥L+3 and q≥20, the entire q≡2 (mod 3) unpadded gate
now follows at paper level: the other residues and slack values use
ModTwo28.md without a four-plane chart. This proves no format having
no integer q satisfying the initial gate; it is a strengthening of
the pencil method, not H3. The finite-moment corner replays are not
Lean and the full formalization of these new geometric arguments
remains open.
