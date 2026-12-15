# Batched arbitrary-remainder reverse incidence in higher leading bands

**M.** Independently audited generalization of the batched proof.
In strict H3 write \(E=nL+Y\) for integers \(n\ge2,Y\ge2\).
If
\[
 a\ge6nY+3,\qquad b\ge100nY^3,\qquad L\ge n(n+1)+2Y,
\]
then every strict critical \(c\) has full actual tangent rank,
with no residue or slack hypothesis. Both \(n\) and \(Y\) are
unbounded. The same Segre geometry as the audited
the pinned simultaneous batched proof and its audited one-sided
sharpening (see DEPENDENCIES.md) is
used below with explicit changed dimensions. This is not
unrestricted H3.

## Actual small and large source spaces

Put \(s=n+1\), \(K=r-nc>0\), \(P=c-K\), and
\(q=L\bmod Y,\ h_0=(L-Y-q)/Y\).
The true critical identity is \(\sigma=KL-Yc\).
Use \(P\) groups of exactly \(n\) labels and \(K\) groups of
\(s\) labels on distinct third-axis coordinate vectors:
\(P+K=c\), \(nP+sK=r\). The \(n\)-label groups are the
receivers and also give actual ordinary crossed contributions;
the \(s\)-label groups are the large sources.
As usual the first+second normal direction at an individual
actual mark has dimension \(L\) after radial quotient.

The \(n\)-owner tangent constraints in the radial quotient
have dimension \(nL-n(n-1)\) generically: the unquotiented
tangent span at \(n\) owner points is
\(n(a+b-n)=nL-n(n-2)\), and the other generic radials are
independent modulo it since the own-quotient excess is
\(E-nL+n(n-1)=Y+n(n-1)>0\).
For each such sending group choose distinct scalar move
weights for its \(n\) labels, all moving toward its chosen
successor. For the ordered cross cell \(x_i\otimes y_j\)
with \(i\ne j\) the two actual summands have an opposite
kernel relation in the local radial quotient. Its moved
contribution is the actual cross tensor multiplied by the
difference of these distinct weights. All \(n(n-1)\)
predecessor crosses therefore constrain a recipient, a
full \(n\times n\) predecessor grid including its radials,
and leave residual normal dimension exactly \(Y\).
For a large source, its \(s\)-owner tangent map onto the
radial quotient is surjective because
\(E\le sL-s(s-1)\), from the stated \(L\)-gate.
Its local true kernel \(H\) has dimension \(sL-E=L-Y\).

The actual common-extension factorization is independent
of group size. In particular let the first \(n\) owner
labels in a large source move and the last stay stationary.
A common extension must restrict at its \(s\) owners to
their prescribed moving covectors. Its compatibility
conditions are exactly the \(s(s-1)\) crossed overlap cells,
and the underlying unquotiented large tangent span has
dimension \(sL-s(s-2)\).

## Allocation and inverse witness

One has \(K\ge4Y,\ P\ge2K,\ h_0\ge2\).
Indeed \(ab/(nL+Y)>5\) at the size bound, by monotonicity
in \(b\ge a\) and \(a^2>5(2na-2n+Y)\) at \(a\ge6nY+3\).
Thus \(r>4nL\) and \(K\ge Yr/E>4Y\).
The strict lower critical bound gives
\(c>(r-1)L/(nL+Y+1)>3r/(3n+1)\), since
\(r(L-3Y-3)>(3n+1)L\). This gives \(P>2K\).

If \(P\le Kh_0\), balance the \(n\)-label recipients into
regular bins of sizes \(\le h_0\). Use the same nonadjacent
pair-group global cycle via Dirac: its largest bin is
\(\lceil P/K\rceil\le P/K+1<P/2\), so every predecessor
is external to its bin. Each chooses \(Y\)
sections of its genuine normal system, with total at
most \(L-Y\) per source. Use the same one-sided structured
rank and geometry below without anchors. Each section
column freely prescribes its \(s(s-1)\) crossed compatibilities
because all regular mover weights including the final zero
are distinct, so the compatibility rank is
\(\min(s(s-1),\text{regular scalar count})\).
If the count is smaller the whole regular coefficient
kernel is already zero; the remaining homogeneous extension
is killed by fixed + free radials. Otherwise the regular
extension dimension is at most \(r-s\), by the same exact
count below with \(q=0\).
This handles all safe widths. The identical one-source construction, without spill sections or anchors and with external predecessors, treats every standalone bin left over from the spill allocation.

If \(P>Kh_0\), use the identical greedy batches and Dirac
cycle of the audited \(n=2\) proof: group the spill targets
in blocks of at most \(q/\gcd(q,Y)\), use
\(m=\lceil s'Y/q\rceil\le Y\) consecutive slot-donors
for a spill batch of size \(s'\), and each large source
has \(h_0\) ordinary recipients. Every donor meets at
most two distinct spill targets because \(q<Y\), and may
send to them by its first and second movers. The
no-neighbor-within-batch cycle exists by the unchanged
\(P\ge Kh_0\ge4Yh_0\). For one batch
\(S=mh_0+s'\le L-Y\) receivers, there are
\(f_0=2nS+s m\) actual target, predecessor, and source
fixed labels. Use \(q\) further genuine radial anchor
labels \(x_{i,*}\otimes y'_{i,\ell}\) per source, where
\(x_{i,*}\) is the sum of its \(s\) raw first vectors;
thus \(f=f_0+mq\).
As before group together the \(m\) regular targets of
each ordinal and group the spills into one family.
A family of \(d\le m\) targets imposes the full \(nd\)
owner axes on each side, the \(d\) distinct predecessor
\(n\times n\) grids, and all \(f\) radial zeros. For every
regular family use at source \(i\) its distinct nonzero
mover weights \(\lambda_{i,j,1},\ldots,\lambda_{i,j,n}\)
and the additional anchor-first line
\(g_{i,j}=\sum_{\ell=1}^n\lambda_{i,j,\ell}x_{i,\ell}\)
against its \(q\) anchor second directions. Choose the
weight vectors so these \(g_{i,j}\)'s are pairwise
independent at that source (the stationary coefficient
is always zero), in addition to all individual weights
distinct and nonzero. Spills get no additional anchor
condition. Choose \(Y\) generic sections from each family
to give its common basis. Its target labels still have
separate actual receiver variables.

## Changed projection counts and base geometry

After a family owner quotient and one additional test
pivot projection, the smallest dimension is
\((a-nY-1)\times(b-nY-1)\).
The second supports of all structured blocks are independent:
their required total at most
\(nd+m(s+q)\le2nY+Y^2<b-nY-1\).
The first blocks are individually independent and
pairwise disjoint before test quotient (each pair uses at
most \(2s\) first directions after owner quotient).
They need not form a joint first direct sum. This is
precisely the audited one-sided sharpening: second supports
already separate the product blocks, so independence of
all first supports is not required.

The fixed-mark count satisfies
\(f_0\le2nL-(n-1)Y,\ f\le2nL+Y^2-nY<r\).
In addition to the raw products, reserving all source
\(s\times(s+q)\) cells and all predecessor grids costs
at most \(m(n(n+1)+nq)+d n(n-1)\).
Hence the total required product-cell count is below
\(2nL+(n+1)Y^2+2n^2Y\), strictly below the smallest
quotient area at the stated sizes. To check the last
inequality, minimize the area minus this count in \(a\),
at \(a=6nY+3\). Its positive \(b\)-term is
\((5nY+2-2n)b\ge4nY b\), and the combined negative terms
are at most \(17n^2Y^2\). Each projected structure is
indeed independent before the generic scattered products
are sampled, by its independent second support. At a
test pivot inside a source the source first axis drops
one dimension; the two anchor vectors \(x_*,g_j\) stay
independent at its stationary pivot (the surviving
mover coefficients are not all equal), and at the
first moving pivot (the stationary coefficient of one
vector is nonzero and that of the other zero). At an
external pivot the ordinary source/pred blocks survive.
Thus ordinary derivative image dimension \(L-2nd\)
holds at the fixed/generic/test pivots used. Two distinct
family images sum to full \(L\) because their owner
first and second stacks are disjoint modulo the pivot;
\(2nY+1\le a,b\). These are genuine projection arguments,
not a general-position assertion about residual normals.

The base-locus classification is unchanged with larger
labels. In a source block the \(s\) diagonal atoms and
the anchor Cartesian block have disjoint second
supports; the latter's regular first plane contains no
individual source first basis vector, since the chosen
\(n+1\) coefficients (including stationary zero) are
distinct and \(n\ge2\). Different blocks cannot mix in
rank one because their second supports are independent
and their first spaces pairwise disjoint. A scattered
single atom fixes its first line by projecting away the
structured seconds, so a structured correction would
need that line in an individual first block, impossible.
For a multi-atom support of less than full first rank
use the one-sided projected second rank ≥2; for larger
support fix full-rank first factors and coefficients,
vary second factors onto the whole matrix quotient, and
count the codimension of rank one against the strictly
smaller structured + projective atom count, paid by the
strict area bound. These are exactly the audited
one-sided rank-one incidence cases.

An owner-axis singleton has dimension at most \(b+nm-2\).
Two finite ordinary pieces, or at most one anchor piece,
have intersection dim at most \(2(nm+n-1)\); an ordinary
unrestricted owner axis cannot meet another family's
anchor in that axis's limited factor, by independence
of the disjoint owner/source labels. Two distinct anchor
pieces can meet only at the same donor by second
supports, and then their common first line is \(x_*\):
the two owner first stacks and that donor's full source
first span total at most \(2nm+s\le a\); divide out those
disjoint owners and intersect the distinct anchor planes.
Their intersection dimension is therefore at most \(q-1\).
For at least five forced systems with at most one anchor,
there are at least three finite ordinary second supports,
of which any common label pair is impossible: the
full owner+predecessor supports are disjoint and only
one outside atom can be added by any source system.
If they have a common label, at least two ordinary atom
lifts remain, giving just that labelled point in the
first factor by \(\le 2nm+1\) label independence.
Thus these multi-base intersections are finite.

For \(t=(h_0+1)Y=L-q\) on overflow, or
\(t=kY\le L-Y\) in a safe bin, choose the \(t\) sections
by successive mobile Bertini. On the next family's
forced stratum there are at most \(Y|I|-1\) previously
forced choices; unconditioned strata use \(Y|I|\).
The singleton inequality \(b+nm-2+Y-1\le L-2\)
and finite-support inequality \(2(nm+n-1)+4Y-1\le L-2\)
hold with room for the harmless plus one. At least two
anchor pieces have dimension \(q-1\), versus earlier
expected dimension \(\ge q+1\), and the other many-base
pieces are finite. Hence the next family is mobile on
the integral previous section. At a generic nonbase
pivot, the full-sum Hall argument selects all previous
gradients and two more from the next family (at most
\(Y+1\) per family, total \(\le L\)); their map has image
dimension at least two. Irreducible Bertini and generic
smoothness yield an integral complete intersection \(X\)
with exact twisted Koszul/Künneth span \(D^\perp\).
Stationary and target-pivot independence give
\(D\cap T_j^\perp=D_j\), the selected family \(Y\)-space,
for each actual receiver \(j\). These rank opens occur
simultaneously.

## Genuine joint extension and rank

On an overflow batch the regular scalar count is
\(L-Y-q\). All crossed compatibility entries per column
are free and scale by the differences of the distinct
source weights; there are enough columns for full
\(s(s-1)\) rank because \(L\ge n(n+1)+2Y\).
The space of possible extensions before exterior radials
has dimension at most
\[
 ab-[sL-s(s-2)]+(L-Y-q)-s(s-1)=r-s-q .
\]
It automatically kills all its own s centers and q
anchors, by the original regular prescriptions.
The other \(f-s-q\) fixed equations are independent on
the homogeneous source tangent annihilator: delete the
\(s\) source directions and sample the remaining
independent structured blocks and scattered products as
above (this quotient has larger area than the minimal
owner-and-test quotient). The residual extension space
therefore has dimension at most \(r-f\), is disjoint
from D by full stationary restriction independence, and
is killed by the same \(r-f\) integral \(X\) points that
cut each actual receiver system to its selected family
space. Common normal bases are allowed on this closed
inverse witness only.

Each source's \(q\) literal anchor kernel tuples consist
of \(x_{i,\ell}\otimes y'_{i,j}\) at its \(s\) owners,
with sum the actual raw anchor. They annihilate regular
outputs and are independent by the jointly specifiable
spill evaluations on the first two movers at all
donors. These evaluations are free from the same
structured grids and actual anchors; prescribe them
as the allocated next-fit rows (zero in the unused
mover, and complete a rank-q probe on unused rows).
Then all spill coefficients vanish. Each batch witness
therefore gives a nonempty actual raw rank-open for the
coupled genuine first derivative. Intersect those opens
and the full radial/triple ranks. The resulting true
derivative onto the cokernel, Schur minor and integer-grid
bridge prove the stated higher leading band claim. The
remaining dimension gates and all negative bands outside
this scope remain open.


## Nonempty perfect middle remainder at unbounded leading multiplicity

For \(n,Y\ge2\) and \(\lambda\) a sufficiently large positive
integer, let
\[
 a=\lambda n+1,\quad
 b=\lambda(\lambda n^2-n+Y),\quad
 L=\lambda^2 n^2+\lambda Y-1,\quad c=(\lambda-1)L .
\]
The exact equality \(ab=\lambda(nL+Y)\) gives
\(r=(\lambda-1)(nL+Y),\ E=nL+Y,\ \sigma=0\).
Also \(K=(\lambda-1)Y\).
For \(\lambda\ge3\), with sufficiently large \(\lambda\) the
strict bounds are immediate from
\(c-b=(\lambda-2)b+(\lambda-1)(a-2)>0\) and
\[
 (a-1)(b-1)-c=(\lambda(n-1)+1)b-\lambda^2 n+\lambda-1>0 .
\]
The stated size gates hold by taking \(\lambda\) large.
Take \(Y\ge6,\ n\equiv1\pmod Y,\ \lambda\equiv2\pmod Y\).
Then \(L\bmod Y=3\), a true middle overflow with \(\sigma=0\)
and \(c-K\lfloor L/Y\rfloor=3(\lambda-1)\).
This checks nonvacuity with \(n,Y\) simultaneously unbounded.
