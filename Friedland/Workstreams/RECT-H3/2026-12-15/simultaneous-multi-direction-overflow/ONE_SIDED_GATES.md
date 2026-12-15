# One-sided audit and reduced gates for batched arbitrary-Y reverse incidence

**M supplement.** The independently audited construction
BATCHED_REMAINDERS.md works with the sharper
\[
               a\ge4Y+3,\qquad b\ge Y^2+6Y+32,\qquad Y\ge2
\]
for every strict critical \(c\) at \(E=2L+Y\), all residues/slacks.
The only change in its geometry is to require independent *second*
structured axes and pairwise-disjoint first blocks where rank-one
exclusion needs them, instead of requiring the concatenated
structured first axes independent. Its allocation, integrality,
shared normal witness, and actual same-batch transfer stay unchanged.

## Exact arithmetic

Write \(q=L\bmod Y,\ K=r-2c,\ P=c-K,\ h_0=(L-Y-q)/Y\) as
in the batch proof. Then \(h_0\ge2,\ K\ge4Y,\ P\ge2K\).
For \(Y=2\) the minimum \(ab/(2L+Y)\) occurs at
\(a=11,b=48\), giving \(11b/(2b+20)>4.5\), so
\(Yr/(2L+Y)>7\). For \(Y\ge3\), the stronger
\(ab/(2L+Y)>5\) holds by \((4Y-7)b>45Y+10\)
at the smallest \(a=4Y+3\) and then monotonicity.
Criticality gives \(K\ge Yr/(2L+Y)>4Y-1\).
In either case \(r>7L\), so \(r(L-3Y-3)>7L\) and
\(c>(r-1)L/(2L+Y+1)>3r/7\), giving \(P>2K\).
The original greedy batch and Dirac allocations follow.

A batch has \(m\le Y\) donors and \(S=mh_0+s'\le
Yh_0+q=L-Y\) total recipients. Thus \(f_0=4S+3m\le4L-Y\),
and with anchors \(f=f_0+mq\le4L+Y^2-2Y<r\).
If for some projection one prescribes all \(m\) full source
\(3\times(3+q)\) grids and all predecessor grids, replace
their raw source/anchor sample counts by the full grids
(the increase is \(m(6+2q)\)), and the predecessor pair
sample count gains at most \(2d\). The needed total is at
most \(4L+3Y^2+4Y\). The minimal projection area
\[
         (a-2Y-1)(b-2Y-1)>4L+3Y^2+4Y
\]
holds: the difference is increasing with \(a\), and at
\(a=4Y+3\) equals \((2Y-2)b-7Y^2-26Y-6\),
positive by the displayed lower bound on \(b\) already
at \(Y=2\).

## One-sided independent structured rows and their rank-one locus

A family's owner quotient removes \(2d\le2Y\) directions
per side, and each required extra pivot projection removes
one more. The \(d\) predecessor-second two-spans and \(m\)
source/anchor second spans (dimension \(3+q\) each before
deliberate own-pivot collapse) are independent in this quotient:
\[
             b-2Y-1>Y(Y+4)\ge 2d+m(3+q).
\]
All first blocks retain their own basis after the corresponding
first-axis quotient (the source's deliberate 3→2 pivot
collapse is unchanged), and any two distinct structured first
blocks before own-pivot projections are disjoint since at most
\(2d+6\le a\) actual independent labels are involved.
Their joint first span is allowed to overlap.
The prescribed full structured product grids are linearly
independent *by their separate second supports*, so subsequent
generic fixed atom sampling and all the structured projection
freedoms still hold by the area bound. In particular this does
not count two first vectors multiplying the same second
column if an own pivot has collapsed them: the original
stationary/moving anchor rank uses the two surviving
independent first vectors exactly as in the audited proof.

For the exact rank-one classification, with no scattered atoms
a rank-one tensor using two distinct structured second blocks
would have the same first line in both corresponding first
blocks, impossible by pairwise disjointness. The source-anchor
rank-one loci within one block are unchanged: the regular
anchor first 2-plane contains none of the three source
diagonal first vectors when \(\lambda\ne0,1\).
If one scattered atom occurs, projection away from all
structured second supports determines its generic first
line. A structured correction in any individual second
block would have to retain that first line, but the atom's
first vector is outside every individual structured first
block. Thus the correction is zero. For two or more
scattered atoms, use the identical incidence proof:
if there are fewer than the first quotient dimension,
first columns are independent and second projection has
rank at least two; otherwise generic first columns have
full rank and the second factor variables map onto the
whole matrix quotient. The parameter cost for coefficient
choices and the structured sum is less than the
rank-one-or-zero codimension by the strict area estimate.
None of these arguments assumes that the concatenated
structured first axis support leaves a complementary line.

## Mobile/base and overlap checks

For two augmented anchor pieces from different donors,
their second label supports are disjoint. For two from the
same donor, the two distinct owner first stacks plus that
donor's source first 3-span jointly use at most
\(4m+3\le4Y+3\le a\) independent raw directions.
Therefore the common piece is as before contained in
\(x_{i,*}\times\mathbf P\langle y'_{i,\ell}\rangle\),
of dimension at most \(q-1\).
An anchor piece versus another family's owner axis
cannot meet in that axis's limited factor, by independence
of at most \(4m+2\) first directions or by the second label
count. Ordinary base caps and two atom lifts need at most
\(4m+1\) first directions (second caps are independent by
their much larger ambient axis), so the original singleton,
two-to-four, and finite five-system base bounds are
unchanged. The inequalities for the mobile Bertini prefix,
\(b+2m-2+Y-1\le L-2\) and \(4m+2+4Y-1\le L-2\),
hold under these gates. Unconditioned nonbase dominance
uses the same inequalities with the harmless plus one.
Generic gradients of distinct owner systems sum to the
full pivot space because two owner first stacks plus test
direction use at most \(4m+1\) independent directions;
second likewise. The Hall and Bertini argument therefore
gives the integral common section and exact \(D^\perp\)
span without modification.

The ambient witnesses may still select equal normal bases
across targets of a family, but each target's actual
normal is cut with its own rows and has separate coefficients.
Regular product sampling and genuine joint anchor action
therefore reproduce exactly the audited batch derivative
minor. Its nonempty raw open, not the closed witness
coincidences, is what is intersected with other batches.
