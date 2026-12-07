# A17, surplus five: optimal stacking on the actual larger core

Independent audit of the small boundary case proposed by the parent. This illustrates that Borel stacking needs the actual common-core conormal dimension, not equality with the expected core dimension.

## 1. Exact core dimension

Take `a=17`, `h=9`, `gamma=5`, `k=14`. Restrict every marked factor to fixed codimension-five supports of dimensions

\[
(p,b,c)=(12,4,4).
\]

The central `12 x 4 x 4` tangent sum is generically the full 192-dimensional space. Indeed split its first factor into six pairs, assign three own points to two pairs and two own points to the other four pairs, and use the exact pair theorem. With total k=14, each pair's partial conormal is

\[
[2b^2-2k-2t(b-1)]_+=[4-6t]_+=0
\qquad(t=2\text{ or }3).
\]

These nonzero maximal minors coexist on the common factor parameter space. All three pair-product lists can simultaneously have rank fourteen, because their ambient dimensions are respectively `16,48,48`. Each pair-rank condition is independently a nonempty open, and these opens intersect the central full-rank open.

The exact tensor-sector identity in `RESTRICTED_CORE_WITH_DEPENDENT_FIRST_FACTORS.md` therefore gives

\[
\dim T_{\rm core}=192+5\cdot14+5\cdot14+5\cdot14=402,
\]

\[
\boxed{\dim K=17\cdot9^2-402=975.}
\tag{1}
\]

The expected core conormal would have been

\[
Z=17\cdot9^2-14(17+18-2)=915.
\]

The restricted family has a real sixty-dimensional excess. It must not be silently replaced by Z. Formula (1) computes its generic actual core exactly.

## 2. Why optimal Borel stacking still applies

The compressed scalar construction has base `a=3gamma+2=17`, exactly the present first dimension. Its pure radial degree parameter is `s=8=gamma+3`. It supplies an injective 51-column homogeneous strip matrix with 56 rows, and actual rank-five detectors for every size-five lower ideal. These facts use the scalar and E-pair constructions; they do not require expected core dimension.

The actual fixed core K remains stable under the same pointwise-support shear/triangular group and contains the fixed unused product sector. Its universally bad five-plane locus is closed and projective. The same Borel fixed-point argument, shear confinement and lower-ideal classification apply. Each detector minor is a nonempty open on the same restricted mark space. The core-rank open giving (1) intersects all of them.

Consequently, for one common mixed tuple on that intersection, independent actual blocks attain residual dimension

\[
\boxed{[975-5q]_+.}
\tag{2}
\]

This is an exact generic statement within this restricted common-mark/head construction. It gives an upper bound for the unrestricted generic conormal; it is not asserted to be the unrestricted exact value when positive. The original parameter-count lower bound is `[915-5q]_+`, which can be strictly smaller.

Cross-head reconstruction remains available on its independent nonempty opens. Thus (2) gives full span whenever `q>=195`.

## 3. Critical count at the new start and the direct parity interval

At q=195,

\[
m=9+2q=399,\qquad r=17q+14=3329.
\]

The exact original tangent-count slack is

\[
r(17+2m-2)-17m^2=60,
\qquad 17+2m-2=813.
\]

Since `0<=60<813`, this point count is exactly the dimension-count ceiling. Hence the original full tangent map spans at the critical count for `(17,399,399)`.

For the same fixed k, the candidate remains critical exactly when

\[
0\le5q-915<33+4q.
\]

Combined with full span q>=195, this holds through `q=947`, namely the odd widths `399,...,1903`. At q=948, width1905, the nu3 surplus-one choice has k=13 and exact core dimension948, so its known scalar construction takes over at the critical count. Thus the direct odd-parity coverage continues after the ceiling change.

## 4. Optional width-one bridge to the other parity

The inherited width-one theorem adds nine points for a=17, provided the old count satisfies `r>=8(m-4)`. At `m=9+2q`, `r=17q+14`, its surplus budget is

\[
r-8(m-4)=q-26>0\quad(q\ge195).
\]

The induced even-width candidate has nu1 surplus seven. It is critical for the even widths400 through628. At width630 the nu1 surplus-three construction has

\[
h=8,\quad k=5,\quad Z=17\cdot8^2-5\cdot31=933,
\quad q=(630-8)/2=311,
\]

and `3q=Z`, so it gives the expected count directly. Surplus three is the smallest positive nu1 congruence class at a=17. Its criticality inequality `0<=3q-933<31+4q` remains valid for every q>=311, so this same construction supplies all subsequent even widths.

Therefore the inherited border theorem together with the audited actual-core argument proves full critical span at every width `m>=399` for a=17. In particular this small boundary case is below `2a^2=578`. This is a sufficient onset, not a claim of the first nondefective width or of an unresolved status for every smaller width.

## 5. Three further small boundary repairs

The same argument works with an upper bound for the actual generic restricted core dimension. If a nonempty core-rank open gives `dim K<=K_max`, intersect it with the scalar-detector opens; Borel stacking yields conormal at most `[K_max-gamma*q]_+`. Equality with this upper bound is unnecessary for a spanning conclusion.

The following exact pair allocations give useful boundary witnesses. In the table, p and b are the restricted support dimensions, and the pair allocation refers to the p-dimensional central first factor.

| a | regime | gamma | h | k | p | b | central pair allocation | proved central corank bound | K_max | q | m | critical slack |
|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|
|21|nu1|7|10|7|14|3|seven groups with t=1|14|1841|263|536|14|
|23|nu3|7|12|19|16|5|five t=2 and three t=3 groups|0|2513|359|730|56|
|29|nu3|9|15|24|20|6|six t=2 and four t=3 groups|24|5181|576|1167|27|

For a21, the t=1 pair formula is

\[
[(3-1)^2-(7-1)]_+ + [3^2-7]_+=0+2.
\]

Thus the central tangent has dimension at least `14*9-14=112`. This is also an upper bound: flatten the central tensor as a 14-by-9 matrix. A sum of seven rank-one tensors lies in the rank-at-most-seven matrix variety, whose dimension is `7(14+9-7)=112`. The generic central rank is therefore exactly112. The full-core sector identity gives

\[
K=21\cdot10^2-(112+3\cdot7\cdot7)=1841.
\]

The ordinary three-slice scalar construction is available because `a=3gamma=21` and `s=10=gamma+3`; its failure to have the expected core dimension was the only missing old small gate. The existing nu1 all-ideal Vandermonde proof applies to the actual K unchanged.

For a23, the pair residual is

\[
[2\cdot5^2-2\cdot19-2t(5-1)]_+=[12-8t]_+=0
\quad(t=2,3).
\]

Thus the central space is full, of dimension400, and

\[
K=23\cdot12^2-(400+3\cdot7\cdot19)=2513.
\]

For a29, the local residuals are

\[
[2\cdot6^2-2\cdot24-2t(6-1)]_+=[24-10t]_+.
\]

They are four for t=2 and zero for t=3. Their sum is24. Hence the central tangent rank is at least `20*36-24=696`, giving

\[
K\le29\cdot15^2-(696+3\cdot9\cdot24)=5181.
\]

No assertion of central rank696 being the generic maximum is needed. In all three cases the k pair products are generically independent in each of the relevant matrix spaces, and their opens intersect the central witness open. For a23 and a29, the compressed scalar construction is at its exact base `a=3gamma+2`, with the required radial degree condition. Thus all three cases admit the Borel stack argument on the actual fixed core.

The displayed q values satisfy `gamma*q>=K_max`. The resulting point counts are respectively `r=5530,8276,16728`. Their original critical denominators are `1091,1481,2361`. The table's slacks are nonnegative and strictly below these denominators, proving that each spanning witness uses exactly the expected critical point count. Later coverage and parity bridges must retain the ordinary critical-ceiling inequalities; they are not asserted merely by holding these k values fixed forever.

## Status

The argument is symbolic and exact. No new rank scan is used. It relies on the pinned exact pair theorem, the compressed actual scalar detector proof, and the inherited Borel/cross-head/width-one statements. It does not assert a Lean verification or acceptance of the original assigned parent.
