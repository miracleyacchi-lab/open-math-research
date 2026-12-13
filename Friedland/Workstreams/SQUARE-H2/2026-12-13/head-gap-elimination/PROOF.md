# Width-six special anchor is unnecessary for any valid large-odd schedule

## Exact scope

The earlier square-only overmark proof needed 23 templates; 19 now have explicit mathematical witnesses. The four remaining h=6 profiles are exclusively for the exceptional overmark deficit v0=2. We eliminate that boundary for **all** valid odd schedules with a>=15 (finite, analytic, fixed or flexible). This does not assert that the old source imports have been pruned, or that the new restricted overmark theorem is compiled. The literal exceptions using a direct rank witness remain separate.

## Telescoping argument, no enumeration

Write a=3+2n, m>=a, r=ceil(am²/(a+2m-2)), L=2m-2, v=m²-r and sigma=(a+L)r-am². Then 0<=sigma<a+L. Let k0 be the triple-head point count, k_i (1<=i<=n) the pair counts, S_i the outgoing carries of the head and pairs, S_n=0. Every pair obeys the actual budget inequality
2v+S_(i-1) <= k_i L+S_i.
For the existing Counts representation the incoming collision sum is exactly the previous nextCarry: nextCarry sums over non-singleton groups in the next block, while the full incoming sum has the additional size-one terms 1*(1-1)=0. The terminal nextCarry is zero by definition. Therefore this identity does not require retrieving or trusting individual schedule rows.

Sum over every pair, cancel the internal carries, and use sum_i k_i=r-k0:
(a-3)v+S_0 <= (r-k0)L.
Since S_0>=0,
k0 L <= rL-(a-3)v = 3v+sigma.

The ceiling lower bound and a<=m imply am²<=(a+2m-2)r<=3mr, hence 3r>=am (m>0). Multiply the head inequality out:
(3m-2k0)(m-1) >= 3r-3m-sigma
> am-3m-(a+2m-2)
= (a-6)(m-1)+(m-4).
For m>=a>=15 the last margin is positive. Divide by m-1>0 and use integer rounding:
3m-2k0 >= a-5 >=10.
The proof uses only total count, pair transfer inequalities, and the ceiling; even the triple head detector/rank conditions are not needed for this bound.

In the old overmark parametrization d=k0-m, the singleton count is m-2d=3m-2k0. The special general anchor width six is needed only when this number is two. Since it is at least ten, use the ordinary singleton-anchor layout h=3+((m-2d-3) mod 3) in {3,4,5}, ordinary triples, and full/residual satellites. The existing 19 square-specific symbolic templates suffice for this restricted overmark route. The general square overmark theorem on *all* 3m-2k0>=2 still needs its four h=6 cases, so one must restrict the premise used by OddHeadScheduleIntegration, not declare the original general theorem proved by an incomplete library.

This covers every existing valid finite schedule and the unbounded regions insofar as the same actual pair count inequalities are proved. The compact-carry-generation independent replay additionally confirmed all generated odd cases (minimum observed gap 14); numerical replay is not required by the theorem.

## Lean source

submission-kernel/HeadGap.lean has the standalone arithmetic chain theorem, without old finite imports, and is added to the targeted strict-check workflow. The sibling ValidHeadGap.lean adapts the count sums and exact rank to the existing OddCountSchedule.Valid interface, as a staged integration candidate. The remaining geometry task is to port the singleton-only local witnesses and route the strengthened head condition to the restricted normalized overmark theorem. Neither the new code nor the full H2 is assumed verified before actual checker receipts. No official PR opened.