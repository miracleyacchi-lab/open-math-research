# Finite reduction for every fixed leading band and positive offset

**M (width tails, not finite rank verification).** Fix integers
\(n\ge2,Y\ge1\), and restrict to strict rectangular H3 formats
with \(E=nL+Y\). Set
\[
 A=6nY+3,\qquad
 B(n,Y)=\max\left(
 100nY^3,\ n(n+1)+2Y,\
 \left\lceil AY(A-2+Y/n)\right\rceil+100(n+Y)^2
 \right).
\]
All formats in this fixed band with \(b\ge B(n,Y)\) have
literal critical tangent surjectivity and the original
integer-grid witness. Therefore the remaining problem in
each fixed band is finite (\(b<B(n,Y)\)). No claim that all
such finite matrices have already been certified, or that
the doubly unbounded \(n,Y\) union is thereby solved.

Dependencies are the independently audited arbitrary-leading
batch theorem h3-batched-overflow-arbitrary-leading-n.md,
published at main 40d0e95b013e69f8d3bfd87190c6ccb8425340c1;
the independently audited leading peeled packet projected
width-tail [PEELED_TAIL.md](PEELED_TAIL.md);
and the movable row-span geometry proved below. The refinements below consolidate the
ordinary safe projected bound including \(Y=1\) and the
minimal strict short axis, and replace the conservative
\(100a^2(n+Y)^2\) tail by the stated smaller cutoff.

## 1. Strict axes and exact small-coefficient lattice

Write \(M=a-n,\ N=a-2,\ K=r-nc,\ P=c-K\), so
\[
 L=b+N,\quad r=M b-nN-Y,\quad
 \sigma=KL-Yc.
\]
Strict \(c>b\) and \(c\le rL/E<r/n\) force \(M>n\),
thus \(a\ge2n+1\) always. If \(a\ge A,Y\ge2\), the
published batch size hypotheses already hold at \(b\ge B\).
Otherwise consider the tail
\[
 b\ge T(a,n,Y):=\left\lceil aY(a-2+Y/n)\right\rceil
                               +100(n+Y)^2 .
\]
Then
\[
 0< YM/n-Yr/E=\frac{aY(nN+Y)}{nE}<1/n .
\]
As \(YM/n\) lies on the denominator \(n\) lattice and
\(K\) is an integer with \(K\ge Yr/E\), one has
\(K\ge YM/n\). Also
\(K<1+M(Y+1)/n\) from the lower critical endpoint.
Since \(M>a/2\), the width gives \(r-1\ge Mb/2\),
\(E+1\le(n+1)L\), and
\(c>(r-1)/(n+1)>Mb/[2(n+1)]\ge3K\).
Therefore \(P\ge2K\).

## 2. All safe width tails, including Y=1

If \(Y\le a+n-1\), balance the n-label receivers across
the \(K\) large sources in ordinary **internal** predecessor
cycles. There are at least two receivers per bin.
For \(k_*=\lceil P/K\rceil\),
\[
 Yk_*<Y(P/K+1)
 \le b-(nN+Y)/M-Y/n<b-n,
\]
because \((nN+Y)-nM=n(n-2)+Y>0\).
Thus \(t=Yk\le b-n-1\le L-Y\) in every bin.
This includes \(Y=1\) without any residue or slack test.
A local bin with \(s=n+1\) source labels has only
\(f=nk+s\) fixed marks, as all predecessors are internal.

Use the genuine \(n(n-1)\) crossed directions of each
ordinary donor, with distinct pivot weights to its
successor. Every target then has its actual \(Y\)
normal variables after requiring the full predecessor
\(n\)-grid, with its diagonal raw radials already
present. The primal rank-one base over its owner
quotient is exactly predecessor grid + single atoms,
or a product with an axis in the owner span: a sparse
multi-atom relation is excluded by first independence
and one-sided second projection, and a full-rank
multi-atom relation by generic second-variable
incidence with rank-one cost
\((a-n-1)(b-n-1)\). A singleton atom cannot have a
nonzero predecessor correction since its projected
second direction fixes a transverse first line.
The structured and ordinary sampling budget
\[
 (a-n-1)(b-n-1)> f+n^2+s^2
\]
holds. For \(a\ge2n+2\) use \(f\le nb+s\) and the
margin \(b-3n^2-5n-3>0\). For \(a=2n+1,Y\ge2\)
use \(f\le nb/2+s\), as predecessors are internal,
and the same large width. For \(a=2n+1,Y=1\),
integer \(K\ge2\) gives \(k<(n+1)b/(2n)\) and
\(f<(n+1)b/2+s\), which fits since \(n\ge2\).
The same bounds pay the first-rank base incidence
and all needed one-sided projections.

At ordinary first x the system image is exactly the
annihilator of its \(n\) second-owner directions.
Its exceptional first caps have codimension at
least two except the predecessor-grid cap when
\(a=2n+1\), a fixed divisor shared by at most two
systems with equal four-part labelled owner/pred
support. Affected evaluation spaces on such a
generic divisor have dimension at least \(b-2n\).
Rank-drop incidence for \(t\) chosen rows therefore
has codimension at least two: two ordinary systems
span all b, costing b against at most \(t-1\)
parameters, otherwise at most one ordinary and
two affected systems give at most \(3Y-1\)
parameters against dimension \(\ge b-2n\).
Thus the integral projective kernel bundle over
ordinary full-row-rank first positions has exact
ambient literal product span: a linear row in its
annihilator has rational row coefficients with no
codimension-one poles, hence constant by
homogeneity. No simultaneous entire zero scheme
normality or square determinant is needed.

At ordinary pivots conditional gradient dimension
is \(L-2n\). For a receiver-owner pivot its unique
exceptional local successor can lose at most
\(2(n-1)\) more through the two pivot cross lists;
the remaining projected predecessor grid is still
independent. Test own radials project zero and are
already required by radial-vanishing restrictions.
Two ordinary systems sum to the full gradient space
(two n-owner stacks plus generic test label).
Any support of at most one ordinary plus one
exceptional easily fits in the available individual
gradient dimensions at the width, so repeated
Hall gives stationary/moving/receiving independence.
For the source's \(s^2\) evaluation cells, preserve
the predecessor and source **second** stacks
disjointly and each first stack independently
(the own quotient has dimension at least s, even
at \(a=2n+1\)); collective first independence
between those two stacks is not needed. Every one
of the \(s(s-1)\) true crossed compatibility cells
is freely assignable per section, with its
nonzero weight difference from the pairwise
distinct source mover weights (include stationary
zero). Thus rank is \(\min(t,s(s-1))\).
The common-extension dimension is at most \(r-s\)
before \(f-s\) exterior radial tests: for full
cross rank use \(t\le L-Y\), otherwise all scalar
coefficients die and \(L\ge Y+s(s-1)\) gives the
bound for the homogeneous part. The same bound
on L ensures zero initial large-source normal.
The identical fixed/free radial elimination over
the integral moving component then gives the
true actual derivative rank.

## 3. The other widths, including Y=1 large axes

If \(Y\ge a+n\) and \(n\ge3\), the leading peeled projected
packet proof applies at the same \(T(a,n,Y)\).
Its width checks only used the stronger
\(100a^2(n+Y)^2\) estimate for the safe arithmetic
\(P\ge2K\) above; in this branch no lower bound
on K by \(YM/n\) is even needed. All geometric
checks already follow from \(b\ge100(n+Y)^2\):
\(u\ge\max(9,\lceil Y/2\rceil+2)\),
\(t\le b-n-1\), \(f\le n\lfloor L/Y\rfloor+Y+3n+1
\le (a+b)/3+Y+3n+1\), and the source/test quotient
\(\ge(n-1)\times(b-n-2)\) pays \(f+n^2+4+(n+1)^2\).
The mixed-grid first cap and the H0 base-free
projected high-pencil proof are unchanged.
For \(n=2\) in this branch use whole original pair packets,
not the higher-leading \(\eta\) peel. The allocation, true
derivative and high–low coupling are those of published
simultaneous-multi-direction-overflow/PACKET_REROUTING.md.
Its restrictive \(a\ge Y+6\) force strata are replaced by
the projected principal component geometry in
h3-five-axis-projected-packet-tail.md. For \(a=5\),
\(Y\ge a+2\) and \(T\) pay all conditions in that note.
For \(a\ge6\), each owner's prior two grids already have
independent total first supports (the first quotient
dimension is at least four), and every exceptional first
cap now has codimension at least two. Second-separated
sampling retains all required cell freedom after a test
projection, individually in each grid, as in the a=5
argument. The smallest source/test quotient
\((a-4)(b-4)\) pays \(2u+Y+3\), since
\(Y\ge a+2\) and \(b\ge100(Y+2)^2\).
Uniformly \(t\le L-Y+1\le b-3\).
The homogeneous H0 open test is unchanged: the surviving
source second cap has incidence cost \(t>a-1+2\)
for the high one-deficit pencil; two free H0 gradients
and the selected rows fit \(L-Y+1+2\le L\).
All fixed high-pencil counts and low probes are inherited.
Thus this branch also applies at \(n=2\).

The two integer branches \(Y\le a+n-1\) and
\(Y\ge a+n\) cover the entire width tail.

For \(Y=1\) at large axes the same audited
batched **safe** proof applies, now with \(q=0\),
\(a\ge6n+3,b\ge100n,L\ge n(n+1)+2\). The arithmetic
\(ab/(nL+1)>5\) follows from
\((a-5n)b>5n(a-2)+5\) at these minima and monotonicity.
Hence \(K\ge4,P\ge2K\); balancing gives \(k\le L-1\)
since the safe ceiling is automatic. Use the
nonadjacent external cycle and \(f\le2nL+n+1\),
dropping all anchor/spill requirements. The same
smallest quotient area exceeds \(f+n^2+s^2\)
(plug \(a=6n+3\), margin \(\ge3nb-O(20n^2)>0\)).
The same owner/atom base strata give mobile
Bertini with one section per family and total
\(L-1\) or fewer. The crossed compatibility rank
is again \(\min(t,s(s-1))\); no new transfer is
needed. Thus the batched large-axis branch
extends to \(Y=1\).

If \(a<A\), the displayed \(B(n,Y)\) is at least
\(T(a,n,Y)\), and if \(a\ge A\) it supplies
the uniform batch sizes for all \(Y\ge1\).
This proves the asserted finite reduction.


## Other canonical leading values

The exact critical deficiency is \(E=\lfloor abL/(c+L)\rfloor
\ge L\) in the strict range, since \(c+L\le ab-2\).
Thus \(n=\lfloor E/L\rfloor\ge1\) for the canonical leading
value. If \(n=1,Y=E-L\ge1\), this is the published fixed
normal dimension problem: \(Y\le9\) is covered by the
small-normal proofs and \(Y\ge9,\ a+b\ge Y^2-2Y+2\)
by normal-eight-nine-and-coupled-cauchy-modules/AXIS_SUM.md
(read at da1e710d5e4ddc17432b6f2d118e676bc52e26e6).
In particular no new peeling is needed for this width tail.
If \(Y=0\), use the established all-positive-budget
theorem rather than this argument: \(f(n)\le E=nL\), so its
canonical index \(t\) is at least \(n\), and \(E\le tL\).
The integer \(n\) is below \(a/2\) by \(c+L>2b\) and
\(ab/(c+L)<a/2\), hence within the canonical range;
an admissible \(t\) exists since \(E\le f(a)\).
Thus every fixed pair of nonnegative offset and admissible
leading coefficient has a finite possible width complement.
This is a **per-band** statement, not a finite set of formats
for the unrestricted conjecture: \(n,Y\) may both grow.

## What finite reduction does not remove

The two indices can both grow. Also, in the genuinely negative
region \(f(n)\le E=nL+Y<f(n+1)\) (otherwise the archived positive
budget proof already applies), one has \(L>n(n+1)+Y\).
Thus the still-negative region already guarantees the initial
\((n+1)\)-source span, with \(L-Y>n(n+1)\). This is not
a bound on \(Y\), on \(n\), or on all still-uncovered widths.
