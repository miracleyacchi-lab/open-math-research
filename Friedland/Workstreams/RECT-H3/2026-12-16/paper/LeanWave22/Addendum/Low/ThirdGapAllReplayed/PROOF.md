# One tail coordinate and two mixed receiver slots

Let (m,n>0), (mle 2n), and (b=(m+2)n+1).
The middle coordinates are
[
 P=((mathrm{Fin},2sqcupmathrm{Fin},m)	imesmathrm{Fin},n)
     sqcup{	au}.
]
An old label lies at each old middle coordinate; (	au) has an ordinary
label and there are (m) dependent labels. The (m+2) third-coordinate
receiver targets consist of two ordinary targets and (m) dependent ones.
For this specialization the (	au) label carries the sum of the two
ordinary targets. Each old label is assigned its single target, and the
dependent labels are assigned to dependent targets by the same cyclic
permutation as the two-coordinate extension. The old labels provide unit
anchors for every target.

**Dependent targets.** Fix one dependent target. Use the existing reserved
old label of its colour, outside both the selected receivers and their
donors, to support the new middle coordinate. The old direct and Cauchy
equations are unchanged. They kill the entire old part. The dependent
first-arm equation has coefficient (-1) at (	au) and now no old part,
so it kills the new coordinate. This is `OneTailClear.dep_clear`.

**The paired ordinary targets.** Let (i_0) be any old row. Choose one
local chart specialization *for both targets together*. In that chart
an ordinary receiver at ((u,i)), (u=0,1), has middle vector
(e_{0,i}+e_{1,i}), with an additional (e_	au) exactly for (u=1,i=i_0).
The tail has middle vector (e_	au+e_{0,i_0}). For colour (d) and
index (j) the old donor is the colour-(d) ordinary label in row (j)
from the cyclic old donor table. Its relevant middle vector is the
one-hot vector at the old inner coordinate ((d,j)). Donors have
voice one; all tested ordinary receiver labels and the tail have voice
zero. In each colour the actual third rows are therefore the (n	imes n)
Cauchy equations, with disjoint, individually distinct receiver and donor
slopes. They kill all inner coordinates in both targets.

The two ordinary direct equations separate their two supported core
coordinates using distinct slopes. In particular the left core coordinate
((0,i_0)) is killed. The two direct equations at the (	au) label
now test the pair consisting of the **sum** of the two target functions at
(	au) and their sum at ((0,i_0)). The two support coordinates have
distinct slopes, so both sums vanish. The latter sum, having zero left
contribution, forces the right core coordinate ((0,i_0)) to vanish.
The ordinary equations at the right receiver of (i_0) then separate
((1,i_0)) from (	au), killing both. The sum already killed at
(	au) gives zero also on the left. The remaining ordinary direct
equations kill every old core coordinate. This joint local system is
verified in `OneTailMixedTest.mix_both`.

**Joint tangent witness.** The weighted third-coordinate frame preserves
all ordinary anchors and spans the required kernel. The weighted mark
equations are obtained by substitution into the actual tangent equations,
including the honest velocity equations for the Cauchy systems.
Injectivity of each pure dependent block and of the *joint* ordinary
block gives a nonempty open. Intersect these finitely many opens with
the ordinary-span and H-chart opens before taking a common witness.
`WeightedEnd.grid_of_weighted` and `OneTailPlan.one_tail` implement
this step and transport the resulting actual tangent witness to the
integer grid. No assertion of independence from separate local rank
counts is needed.

**Critical rank and scope.** At (c=b+m+2) the condition
(m(m+4)<2b+m+4) is exactly (operatorname{expected}(4,b,c)=2b+m).
For (bge4) and (m+2mid b-1) it also implies (mle 2n) for
(n=(b-1)/(m+2)>0). Thus `long_gap_offset_one` is a genuine
unbounded-gap result. With (m=3) this closes all (bequiv1mod5)
with (bge11). The remaining small representative (b=6) and all
other congruence classes were already certified in Wave21. The terminal
`third_gap_all` covers every strict admissible instance (a=4,c=b+5).
