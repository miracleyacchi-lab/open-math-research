# Adding five-slice groups to the exact pure-allocation bound

2026-12-08 JST. This corollary uses `FIVE_SLICE_PARTIAL_TANGENTS.md` and
the earlier exact pair, triple and four-slice partial-tangent theorems.
It retains every original radial arm and uses a common actual-factor
parameter space. It does not assume joint independence of mixed arms.

Let `a>=13` be odd, `m>=a`, and put

\[
r=\left\lceil\frac{am^2}{a+2m-2}\right\rceil,
\quad L=2m-2,\quad H=m^2-r,
\quad n_d=\left\lfloor\frac{dH}{L}\right\rfloor,
\quad e_d=dH-Ln_d\quad(d=2,3,4,5).
\]

For any partition `a=sum_d d c_d`, start with `n_d` pure marks in each
dimension-d first group. There are
`k=r-sum_d c_d n_d>=0` additional marks. Allocate one additional own
mark to each of the k largest residuals among the multiset containing
`c_d` copies of `e_d`, or fill all groups if fewer remain. Any spare
marks may be used only for their first arms. Let B be the sum of the
unselected residuals.

**Corollary.** The unrestricted generic original tangent corank satisfies
`delta<=B`. One may minimize B over these partitions, then use the prior
primitive-Pluecker condition

\[
\operatorname{lcm}(\gcd(r,a),\gcd(r,m))\mid\delta.
\]

In particular B smaller than this positive divisor gives full original
span and the expected generic rank. This is the same optimization as
the earlier four-slice allocation theorem with the extra permitted size
five. It is a comparison against that specified sufficient bound, not a
claim of newly resolved literature cases.

## The new local hypothesis is automatic

The cited four-slice allocation theorem already checks that `n_d` and
`n_d+1` lie in its local ranges for `d=2,3,4`, for all odd `a>=9,m>=a`.
For the new size five, write `r=am^2/(a+2m-2)+eta`, where `0<=eta<1`.
Then

\[
\frac{H}{L}=\frac{m^2}{a+2m-2}-\frac{\eta}{L}.
\]

Since `a<=m`,

\[
\frac{5H}{L}>\frac{5m^2}{3m-2}-\frac5{2m-2}>m
\]

for `m>=13`; the last inequality follows after multiplication by the
positive denominators. Therefore `n5>=m`. Also

\[
n_5+1\le\frac{5m^2}{a+2m-2}+1.
\]

The function `m/(a+2m-2)` increases with m when `a>2`, and hence

\[
\frac{5m}{2}-\frac{5m^2}{a+2m-2}
=\frac{5m(a-2)}{2(a+2m-2)}
\ge\frac{5a(a-2)}{2(3a-2)}
\ge\frac{715}{74}>\frac{19}{2}.
\]

The middle expression increases for `a>=13` (its derivative has numerator
`3a^2-4a+4>0`). Consequently
`n5+1 < (5m-17)/2`. Both own counts therefore lie in the sufficient
range of the five-slice theorem, which guarantees its exact condition
`v>=5` for every residue p.

## Actual-factor composition

For a dimension-d group with t own marks, all other marks contribute
first-only arms. Its exact local conormal is

\[
[dm^2-t(d+2m-2)-d(r-t)]_+=[dH-Lt]_+.
\]

Thus the base count contributes `e_d`; one promotion makes it zero.
Each local nonzero minor pulls back to a nonzero polynomial on the same
global actual-factor space: its own factors and all external long pairs
are independent parameters there. Their finite product is nonzero.
At an intersection point the first-group splitting makes the conormal
the direct sum of the local conormals, giving dimension B. Unrestricted
generic corank cannot be larger. Finally
`sum c_d n_d <= aH/L <= r`, proving the claimed nonnegative k.

The optimality of selecting the largest residuals is the same scalar
exchange argument as in the four-slice theorem. This corollary requires
no new mixed-receiver hypothesis and no new external theorem.

## Exact comparison and an explicit allocation

`scan_five_slice_allocations.py` exhaustively compares the old permitted
sizes `{2,3,4}` with `{2,3,4,5}` on the specified 5,780-format domain:
odd `a=13..51`, `a<=m<=10a`. It checks the new local range at both base
and promoted counts for every format. The raw upper bound decreases in
4,269 formats. The number with zero raw upper bound changes from 762
to 1,262; after the same inherited divisor rounding it changes from
790 to 1,306. These are comparisons of two stated sufficient criteria.
They are not counts of previously unknown ranks, all repository coverage,
or all published results. The executed exact results and examples are
saved in `FIVE_SLICE_ALLOCATION_CHECKS.json`.

For instance, `(a,m,r)=(13,22,115)` admits the partition `3+5+5` and
own counts `27,44,44`. Here `H=369,L=42`, and

\[
3H-27L=-27,\qquad 5H-44L=-3.
\]

Both five-slice groups have `q=7,p=1,v=7`, within the proved local
range. The triple uses the earlier overmarked theorem. All three local
conormals vanish on a common actual-factor open, proving full rank at
the expected count 115. The old optimized `{2,3,4}` scalar bound on this
format was 12 and the divisor was one. This example explains the extra
local building block's effect without asserting that this particular
format lacked any other earlier proof.
