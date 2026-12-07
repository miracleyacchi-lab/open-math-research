# Independent geometry audit of the even-axis finite closure

2026-12-07 JST. Original target:
`Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2`.
This note audits the actual geometric implications needed by the new finite
closure. It does not claim to have rerun the 90,343-anchor scan, the literal
finite certificates, or a Lean kernel. Those have separate audit records.

## Finding

The new arbitrary-core asymmetric GUC is valid under its stated integer
and geometric hypotheses. In particular, the unequal-width baseline is

\[
A_j=Q-eF-2e w_j,
\]

and active blocks with zero owned labels still contribute their `2eB`
pure compatibility slots. Neither positivity of both `A_j` nor equality
of the two angular widths is a hidden geometric requirement. The code's
more restrictive test `A_j >= 0` is safe, including equality.

The `k=0` pure branch, the existing short-head and disjoint-component
branches, and the even universal width-two border also provide valid
actual-factor implications. The exact small-axis anchors are identified
below. Consequently these geometric dependencies support the proposed
all-even closure when combined with the separately verified finite
arithmetic and literal certificates. No unrestricted different-pair
shared-core transversality or unaccepted PR is needed.

## Sources and provenance

The new source is `continuation_closure_sources/PROOF.md`, Git blob
`5a81d4f1c6a49d73b5668778cf39a07e58fdc14a`, read at repository head
`ed3741841196fa3acf1520eb2624d465b0ca8a50`.
The exact source URL is recorded in `continuation_closure_sources/SOURCES.json`.
Its executable criterion in `scan.py` was read directly for hypothesis
matching; this note makes no independent claim about the total scan count.

Other inspected sources are:

| Source | Git blob or local audit |
| --- | --- |
| Arbitrary core and independent scalar quotas | `6aef27e3f4f34a724050b32e2b38875d694addff` |
| Reduced-core actual strip construction | `2c7d018ae23202e5d6be02c30803323007166caa` |
| Priority-lane active/inactive block construction | `e9df10c515e1987d3845534d65e74218d13e724b` |
| Dynamic ownership construction | `6d6179f538780ab6c632eba8535b19e8426d9bb6` |
| Generic overmarked core | `986f6f6f2534864c1a05ddc57bbb00d1d7f8047f` |
| Multiple-owner core rank | `dbe7e775d24f0f69eb5ba8d54841023d9f6cf643` |
| Universal border | `8a13ad2749218954d25d2368d71983664490c57e` |
| Short-head tail and Segre dependency review | `continuation_shared_geometry/SHORT_HEAD_AND_THRESHOLD_43_GEOMETRY_AUDIT.md` |
| Disjoint-component actual transfer review | `continuation_shared_geometry/DISJOINT_COMPONENT_TRANSFER_AUDIT.md` |

The universal-border source is local at
`continuation_sources/universal_border.md`; its stable URL is
<https://github.com/miracleyacchi-lab/open-math-research/blob/ed3741841196fa3acf1520eb2624d465b0ca8a50/Friedland/Research/2026-12-07/assigned-square-parent-universal-border/PROOF.md>.
The exact variable-core dependency was fetched by blob and saved in `deps/`.

## 1. Hypotheses of the asymmetric theorem

Let `a=2s`, `d=s-1`, `m>=2s`, and

\[
r=\left\lceil\frac{sm^2}{m+d}\right\rceil.
\]

Choose integers `1<=h<=d`, and put

\[
W=m-h,\qquad k=r-sW,\qquad e=d-h,\qquad Q=h^2-k.
\]

The active construction assumes `1<=k<=h^2` and

\[
L=\min\left(h,k,\left\lfloor\frac{d-2e}{2}\right\rfloor\right)\ge1.
\]

Choose nonnegative integer block counts `q_{2j},q_{3j}` for `j=0,1`, with

\[
w_j=2q_{2j}+3q_{3j}\ge2,\qquad
F+w_0+w_1=W,\qquad F=0\text{ or }F\ge2,
\qquad U=Q-eF>0.
\]

The core and head ownership counts are nonnegative integers satisfying

\[
\sum_i z_i\le k,
\quad x_{ij}\le q_{2j}L,\quad \sum_i x_{ij}\le q_{2j}k,
\quad y_{ij}\le q_{3j}L,\quad \sum_i y_{ij}\le q_{3j}k.
\]

A zero block count forces its corresponding quotas to be zero. No
condition `k<s`, no minimal-core convention, and no equality between
`w_0` and `w_1` is used. The mixed products can be generic for every
`k<=h^2`; simultaneous independence of all needed subsets of at most `h`
of each factor list is a nonempty polynomial open.

## 2. Why the unequal-width baseline is correct

Consider one pair and one active head block of width `B`, targeting scalar
angle `j`. It has `2dB` external radial equations and `2hB` strip
unknowns. The exact regularized equations under its slope collision are

\[
\sum\alpha\phi'(V)+\sum\beta\psi'(U)
       =-\epsilon^{q_i}F_i(0,1)(U,V),
\]

\[
\sum\alpha\kappa\phi'(V)+\sum\beta\kappa\psi'(U)
       =F_i(1,\theta_j)(U,V).
\]

After solving a designated square interpolation subsystem and passing to
the leading limit, all compatibility rows depend only on the targeted
scalar. This conclusion holds also if this pair owns no mixed head row.

At the repeated-derangement witness, retain `l` mixed labels for the pair.
The projected row and column interpolation spaces have annihilator
dimensions `e+l` each. Their selected row and column labels can be
disjoint precisely when

\[
2(e+l)\le d.
\]

Independent rescaling of edge `U` and `V` factors isolates these two label
sets, producing `(2e+2l)B` scalar rank-one evaluation slots. The needed
inverse-basis minors are nonzero opens on the same actual tail variables.
The inequalities `l<=h` and `l<=k` supply the needed marked factor
independence and number of labels. Thus the floor cap in `L` is exactly
the previously audited sufficient capacity; it has not been weakened.

In particular `l=0` supplies `2eB` scalar slots. It would be incorrect
to replace these by `eB` common slots: this pair is active and its first
slopes collide at angle `j`, even when no mixed label is retained for it.

An inactive filler block has noncolliding slopes. Scaling its interpolation
tails to zero leaves `eF` independent rank-one evaluations imposed on
both scalar components, so it supplies the common quotient of dimension
`U=Q-eF`.

Summing the active contributions in angle `j` gives

\[
C_{ij}=2e w_j+4x_{ij}+6y_{ij}.
\]

Therefore its scalar residual dimension is

\[
R_{ij}=[U-C_{ij}]_+
       =[Q-eF-2e w_j-4x_{ij}-6y_{ij}]_+.
\]

When both angular widths equal `(W-F)/2`, this reduces to the earlier
baseline `Q-eW`. The new formula is its blockwise unequal-width version.

## 3. Packing and one actual parameter

At each angle, distribute a pair's width-two tokens consecutively around
its `q_{2j}` cyclic slots, continuing the cyclic position between pairs.
Each pair's slot count is at most `ceil(x_{ij}/q_{2j})<=L`, and the total
at each slot is at most `ceil(sum_i x_{ij}/q_{2j})<=k`. The width-three
slots are independent and obey the same argument. No common number of
slots between the two angles is required.

For each block, the resulting retained counts can be put in consecutive
mixed-label intervals in pair order. Any unretained label rows may be
discarded; their actual additional equations can only improve rank.
The affine lower-envelope construction supplies intercepts `b_{ib}` for
those head counts and independent intercepts `b_i^c` for the core counts.
Choose integers so that

\[
p_{il}=C+b_i^c-2il\ge0,
\qquad q_{ib}=D_b+b_i^c-b_{ib}>\max_l p_{il}.
\]

Use actual mixed first coefficients `epsilon^{p_il}` and actual pure
slopes `theta_j+epsilon^{q_ib}kappa_it`. Then a mixed head contribution
has exponent

\[
p_{il}-q_{ib}=C-D_b+b_{ib}-2il,
\]

which isolates the requested block owner. Core rows isolate their
independent core owner. Pure radial equations do not depend on the mixed
amplitudes; mixed first arms still impose all `k` marked products on every
pair. The same one-parameter construction works for different angular
block counts. It also works for zero retained head counts.

After the limit, all retained mixed rows and pure compatibility rows are
separated by pair. For a fixed pair, different head blocks have independent
tail variables, and its common and scalar evaluation families can be
chosen independently by the actual repeated-derangement construction.
The full-rank local minors and projected-basis minors coexist on the
unrestricted actual parameter space. Because the final matrix separates
by pair, its pairwise nonzero minor conditions can be intersected with
all strip determinant conditions. The one-parameter nonzero minor then
lifts to genuine finite parameter values.

This is the specific reason separate pair witnesses suffice here. It does
not justify independently general residual spaces in a still-coupled
different-pair core map.

## 4. Local core cuts and saturation cases

After the marked products and filler rows, use the previously audited
exact core dimensions

\[
M(z)=
\begin{cases}
0,&z=0,\\
\min(U,2h-2),&z=1,\\
\min(2U,2z(h-1)),&z\ge2,
\end{cases}
\]

\[
J(z)=
\begin{cases}
\min(U,z(2h-z-1)),&0\le z\le h,\\
U,&z\ge h.
\end{cases}
\]

These include the overmarked case `k>=s` and the saturation case `z>=h`.
In the latter, the first `h` selected generic marks may be put on a
diagonal by independent changes of core bases. Distinct first slopes at
their endpoints kill both scalar coefficients at every remaining cell,
so the two-scalar core row rank is `2U`; no further labels are required.

Independent scalar evaluation families with residuals `R_{i0},R_{i1}`
leave the exact local dimension

\[
\max(0,R_{i0}+R_{i1}-M(z_i),
          R_{i0}-J(z_i),R_{i1}-J(z_i)).
\]

Summing these gives the new GUC upper bound. This formula remains valid
when one scalar residual is zero, including when its baseline `A_j=0`
before any owned slots. If `A_j<0`, the pure scalar rows already saturate
that quotient, and the positive part still gives zero. Thus strict
positivity of `A_j` in an older sufficient-theorem presentation is not
a geometric requirement for the block argument.

The new statement explicitly requires `U>0`. The scan enforces that
requirement and also `Q>0`; it does not invoke the positive-`U` theorem
outside its domain. If `U<=0`, a separate simpler argument using filler
and marked first arms would already kill the core, but that extension is
unnecessary for any claimed scan success.

Signed target values such as `-1` in the integer planner are not interpreted
as negative dimensions. They merely ask for surplus scalar rows. The scan
eventually recomputes `R_{ij}=max(0,A_j-4x-6y)` and checks all three literal
local cuts. The geometry depends on those recomputed nonnegative values.

## 5. The pure k=0 branch is independent of the active cap

Suppose `r=sW`, `h=m-W` lies in `[0,d]`, and `h^2<=eW`, where `e=d-h`.
Use only pure points, dividing the head width into blocks at least two.
Here `W>=m-d>=s+1`, so a decomposition into widths two and three always
exists in the closure's range.

If `h=0`, the own-pure vectors form bases of both long factors, and the
distinct own slopes kill every conormal entry. There is no strip or core
left to solve.

If `h>0`, fix a pair and use a repeated-derangement witness in every
block. `h` external labels supply independent `U` and `V` interpolation
bases and solve its `2hB` strip coordinates. Scale both factors of those
basis tails by `delta`. The solved strips are `O(delta)`; the remaining
`eB` external points tend to actual common rank-one evaluations on both
scalar core components. Across blocks there are `eW` independently
selectable products, which span the `h^2` scalar matrix space under the
stated inequality. Separate pair rank opens intersect because the pure
conormal system is block diagonal by first summands.

This proof uses neither mixed labels nor `L>=1`. Applying the active
capacity test to this separate branch would be an unnecessary restriction.

## 6. Other geometric branches at small s

The disjoint-component source's large-`s` estimates are arithmetic
sufficient conditions, not hypotheses of its actual transfer. The actual
transfer applies at small `s` when its exact conditions hold: `h=d`,
`e=0`, one label per component, scalar cap and core visibility bound, and
disjoint positive supports of members within every block. The finite
`plan` checks these conditions. A zero count supplies no residual pure
compatibility rows because `e=0`, as required by the transfer proof.

The short-head sufficient condition likewise only needs block widths at
least two, residual dimensions at most `2d-3`, and the total core budget.
Its independently reviewed Segre-section and pooled-core proof applies
for all `d>=4`; there is no threshold 43 or 100 in those geometric lemmas.

Thus using these branches below the formerly stated large-even threshold
is legitimate when their precise integer hypotheses are checked.

## 7. Independent proof of the even width-two border

Let `a=2s>=4`, `m>=a`, and set

\[
r_0=s(m-s+1)=s(m-d).
\]

Add `a` points with first factors the coordinate vectors of the first
space, new heads `(1,t_i)` in both long factors, distinct positive `t_i`,
and old tails `Y_i,Z_i`. A conormal supported on the border has zero
old-by-old block. The two long arms at its own extra point give exactly

\[
F_i(y,z)=(y_1-t_i y_0)p_i(z'-z_0Z_i)
 +(z_1-t_i z_0)q_i(y'-y_0Y_i)
 +c_i(y_1-t_i y_0)(z_1-t_i z_0).
\]

The first arms at the other extra points impose

\[
p_i\!\left(\frac{Z_j-Z_i}{t_j-t_i}\right)
 +q_i\!\left(\frac{Y_j-Y_i}{t_j-t_i}\right)+c_i=0
\qquad(j\ne i).
\]

Reserve `s-1` old coordinates for each of `p` and `q`. Use the tail
monomials of degrees `2,...,s` in `Z_j`, and degrees `s+1,...,2s-1` in
`Y_j`, with all other tails zero. For fixed `i` the displayed expression
is a polynomial in `t_j` of degree at most `2s-2`. Its coefficients are
the reserved variables and `c_i`, in a triangular polynomial basis with
distinct leading degrees `0,...,2s-2`. It vanishes at `2s-1` distinct
nodes, hence all these variables vanish.

There remain `M=m-s+1` free old coordinates in each `p_i,q_i`. For each
one, use `s` old points with both old long factors that coordinate unit,
and first factors the sums of disjoint pairs of coordinate vectors.
The two new-coordinate arms yield the coefficient matrix
`[[1,1],[t_i,t_j]]` on each slice pair, separately for `p` and `q`.
It is invertible. Thus `sM=r_0` old points kill every remaining border
conormal coefficient. Extra old points may be appended, so the border
is full whenever `r>=r_0`.

This also matches the necessary border column budget: its dimension is
`a(4m+4)`, the old new-coordinate arms give at most `4r` dimensions, and
the `a` extra tangents give at most `a(a+2m+2)`. Hence
`4r>=a(2m-a+2)` is necessary, and the construction attains it in the
even case. No odd interpolation gadget is needed for this closure.

## 8. The border glues to any existing span witness

A maximal span minor in the old factor variables is a nonzero polynomial.
A maximal border minor is a nonzero polynomial in those same old factors
and the extra factors. Both nonempty opens pull back to the same
irreducible affine parameter space, so they intersect. It is therefore
unnecessary for the explicit old factors in the border witness to equal
those of a previously chosen span witness.

At a common choice, first generate any requested border tensor using the
border columns. The remaining error is supported entirely in the old
block and can be corrected using old tangent columns. This proves

\[
\operatorname{Spans}(a,m,m,r)
\Longrightarrow
\operatorname{Spans}(a,m+2,m+2,r+a)
\quad(r\ge s(m-d)).
\]

At the expected rank,

\[
R_a(m)=s(m-d)+K(m),\qquad
K(m)=\left\lceil\frac{sd^2}{m+d}\right\rceil.
\]

`K(m)` is positive and nonincreasing. Therefore the border always
applies, and it propagates the expected rank exactly when
`K(m+2)=K(m)`. Every strict drop becomes a separate anchor. The finite
closure is thus a valid induction from the listed finite anchors and the
independently proved continuous tail; it is not extrapolation from a
numerical cutoff. No auxiliary cross predicate or unaccepted reduction
is required.

## 9. Exact a=4,6,8 anchor dependencies

For `a=4`,

\[
R_4(m)=2m-1\qquad(m\ge4).
\]

Thus only the two parity bases `(m,r)=(4,7),(5,9)` are needed. The even
border handles every subsequent width. This removes any need to reprove
the older explicit one-width a=4 recurrence once those two literal seeds
are independently certified.

For `a=8`,

\[
R_8(m)=4(m-3)+\left\lceil\frac{36}{m+3}\right\rceil.
\]

Taking the first width in each parity and every strict correction drop
in that parity gives exactly:

| `m` | `K(m)` | `R_8(m)` |
| ---: | ---: | ---: |
| 8 | 4 | 24 |
| 9 | 3 | 27 |
| 10 | 3 | 31 |
| 15 | 2 | 50 |
| 16 | 2 | 54 |
| 33 | 1 | 121 |
| 34 | 1 | 125 |

For `m>=33`, the correction stays one forever. The old exact local-grid
source and direct width-34 source were fetched and read, but the root
audit has now produced fresh full original-Jacobian certificates at both
widths. Consequently the current closure can rely solely on the seven
literal bases plus the independently proved universal border, without
using the old grid gluing or private grow theorem.

The root reported fresh GF(3) full ranks for `(4,4;7)`, `(4,5;9)`,
`(8,33;121)`, and `(8,34;125)`: respectively `64,100,8712,9248`, with
literal factors and independent verification recorded separately in
`continuation_closure_audit/literal/`. This note uses those as finite
dependencies and does not relabel them as checks executed by this audit.

The optional `a=6` statement similarly needs exactly
`(m,r)=(6,14),(7,17),(10,25),(11,28)`, from
`R_6(m)=3(m-2)+ceil(12/(m+2))`. The assigned parent excludes this axis,
but its separate finite certificates and the same border suffice for the
source's additional claim.

## 10. What the combined closure establishes

For each fixed format, full literal tangent span makes some `am^2`-square
minor of the original polynomial Jacobian nonzero. Its total degree is
at most `2am^2`. The Cartesian grid `{0,...,2am^2}` in every factor
coordinate cannot annihilate a nonzero polynomial of that degree, by
induction and the univariate root bound. The original
`Fin(2am^2+1)` fixed factors and the subsequent surjectivity quantifier
follow exactly. Finite-field full ranks supply this nonzero characteristic
zero minor by the same integral determinant argument.

Combining the valid geometric criteria with the separate anchor
enumeration, literal finite certificates, and the already audited large
even and continuous-tail proofs supports all even first axes in the
assigned square problem at paper/computer-assisted level. It does not
prove arbitrary odd first axes or rectangles. The new auxiliary CI status
is distinct from formalization of these geometric and certificate
implications, and does not by itself certify the whole assigned parent.
