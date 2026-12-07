# Optimized two-parity tail from compressed surplus blocks

2026-12-08 JST. Independent arithmetic and restricted-core audit. The geometric inputs are `../core/COMPRESSED_NU3_SCALAR_COPY_PROOF.md`, `../core/RESTRICTED_CORE_WITH_DEPENDENT_FIRST_FACTORS.md`, the earlier nu1 scalar theorem, and the actual width-one border. The original tangent map is used throughout. This is not a Lean kernel verification.

## 1. Uniform conclusion and exact starts

For odd a>=13 put

\[
s=(a-1)/2,\quad b=a-2,\quad C=ab^2,\quad
R_a(m)=\left\lceil\frac{am^2}{2m+b}\right\rceil.
\]

The inputs below prove actual tangent span at R_a(m) for every integer

\[
\boxed{m\ge2a^2,\qquad a\ge13\text{ odd}.}
\tag{1}
\]

A stronger clean consequence is

\[
\boxed{m\ge\lceil3a^2/2\rceil,\qquad a\ge17\text{ odd}.}
\tag{2}
\]

The exact sufficient start is as follows. Except for the five small rows in the following table, let delta be the largest positive odd integer with3delta<=a:

\[
\delta=2\left\lfloor\frac{a-3}{6}\right\rfloor+1.
\]

Set p=0 if delta is3 modulo4, and p=1 if delta is1 modulo4. Then

\[
\boxed{L(a)=2\left\lceil
\frac{C-\delta(b+2p)}{4\delta}\right\rceil+p.}
\tag{3}
\]

This is the first width of parity p satisfying delta(2L+b)>=C. Both parities are covered for every m>=L(a).

| a | Leading regime | Surplus delta | Actual-core upper bound kappa | First block index | L(a) |
|---:|---|---:|---:|---:|---:|
|15|nu3|3|612|204|416|
|17|nu3|5|975|195|399|
|21|nu1|7|1841|263|536|
|23|nu3|7|2513|359|730|
|29|nu3|9|5181|576|1167|

At a13 the ordinary formula gives L=258. The finite changes in the table do not affect

\[
L(a)=\frac32a^2+O(a).
\]

These are sufficient starts. Earlier individual or uniform results may cover smaller widths. The pre-tail family remains unbounded as a varies.

## 2. Available surpluses and the largest useful pair

For nu1, a positive odd surplus t has congruence t=-a modulo4 and parameters

\[
h_1=s,\quad k_1=(a+t)/4,\quad
Z_1(t)=\frac{C-t(2a-3)}4.
\]

The expected-core theorem is available at t1,a>=11; t3,a>=13; t5,a>=19; t7,a>=25; and all odd t>=9,a>=3t, retaining the congruence.

For the compressed nu3 theorem, a positive odd surplus g has congruence g=a modulo4 and

\[
h_3=s+1,\quad k_3=(3a+g)/4,\quad
Z_3(g)=\frac{C-g(2a-1)}4.
\]

Its expected-core sufficient ranges are g1,a>=9; g3,a>=15; g5,a>=21; g7,a>=27; g9,a>=33; and all odd g>=11,a>=3g+2, with the congruence retained. The four relaxed-core repairs in Section3 extend the necessary small leading cases.

For a>=13 the formal maximal caps are

\[
T_0=4\lfloor a/3\rfloor-a,
\qquad H_0=a-4\lceil(a+1)/6\rceil.
\tag{4}
\]

The nu1 cap T_0 is available except that at a15 it must be replaced by1; its a21 leading level is supplied by a relaxed-core repair. The nu3 cap H_0 is available, with relaxed-core repairs at a17,a23,a29. All smaller positive surplus levels of the same congruence class are covered by the expected-core ranges above.

Outside a15, the two largest available levels are adjacent:

\[
\{T_0,H_0\}=\{\delta,\delta-2\}.
\]

For a=6n+1 or6n+3 the leading level is nu1; for a=6n+5 it is nu3. Equivalently, the leading level is nu1 if delta=-a modulo4, and nu3 otherwise. At a15 the available pair is nu3 surplus3 and nu1 surplus1.

This optimizes the two orientations. Always starting from nu1 at H_0+2 would ask for an unavailable level when nu3 is the leading regime. The reverse width-one bridge in Section5 is required in that case.

## 3. Relaxed-core repairs: only an upper bound is needed

The scalar detector and Borel argument do not require the shared-mark core to have its expected dimension Z. They work on its actual conormal K. If dim K<=kappa, the constructed family has conormal at most[kappa-dq]_+ at surplus d, and hence is full for q>=ceil(kappa/d).

This is an upper bound for the unrestricted original generic conormal. It must not be relabeled as its exact generic dimension when kappa>Z. Even within the restricted family, equality with kappa is not claimed when only an upper bound for the core was proved.

For codimension-d support spaces of dimensions p=a-d and b0=h-d, decompose the full marked tangent image into its central p-by-b0-by-b0 sector and the three sectors with exactly one unused factor. If the three pair-product spans have rank k and the central corank is at most c0, then

\[
\dim K\le ah^2-pb_0^2+c_0-3dk.
\tag{5}
\]

All needed pair-product ranks coexist because k<=min(b0^2,pb0). The central tangent bounds below follow from the previously proved exact pair partial theorem. The nonzero central and product minors meet the scalar detector opens in the same irreducible restricted mark space.

| a | d | h | k | p | b0 | Central pair distribution | c0 | kappa | Expected Z |
|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|
|17|5|9|14|12|4|4 pairs with t2,2 pairs with t3|0|975|915|
|21|7|10|7|14|3|7 pairs with t1|14|1841|1827|
|23|7|12|19|16|5|5 pairs with t2,3 pairs with t3|0|2513|2457|
|29|9|15|24|20|6|6 pairs with t2,4 pairs with t3|24|5181|5157|

Here each pair sees E=k-t outside first arms. At a17 the ordinary pair residual is[32-28-6t]_+=0 at t2 or3, so the central rank is192. At a21 the t1 formula gives[4-6]_++[8-6]_+=2 per pair, totaling central corank14. At a23 the residual is[50-38-8t]_+=0 at both used t values, so the central rank is400. At a29 it is[72-48-10t]_+, equal4 at t2 and0 at t3, giving corank at most24. This proves all four bounds in (5).

The scalar degree and compressed-slice hypotheses do hold in these cases. The obstruction in the earlier expected-core theorem was the core count, which has now been replaced by (5). No assertion is made that the expected-core hypotheses themselves hold.

At the four proposed starts, the candidate point-count slack d*q-Z is respectively60,14,56,27, while its denominator2m+a-2 is813,1091,1481,2361. Thus each start is critical despite the larger core. At later widths the same leading surplus remains usable through its exact critical interval; the next lower surplus has its ordinary expected-core theorem.

## 4. Exact intervals and positive width-one budgets

For either nu in{1,3}, write

\[
h=(a+\nu-2)/2,\quad k=(a\nu+d)/4,\quad
E_\nu=2a+\nu-4,\quad Z=(C-dE_\nu)/4.
\]

At m=h+2q,r=aq+k the exact slack is

\[
r(2m+b)-am^2=dq-Z.
\]

Consequently the count is critical exactly when

\[
0\le dq-Z<4q+E_\nu.
\tag{6}
\]

For d>4 its exact interval ends at

\[
\left\lceil\frac{Z+E_\nu}{d-4}\right\rceil-1,
\]

and the next surplus starts at the immediately following q, because its core value is Z+E_nu. The minimal surplus1 or3 has no upper endpoint. For a repaired leading level replace only the lower full-span endpoint by ceil(kappa/d), and keep this same critical-count upper endpoint.

The width-one theorem adds s+1 points when r>=s(m-floor(s/2)). Every leading level in this note satisfies d<=a/3. For either regime,

\[
\frac Zd\ge\frac{3(a-2)^2-(2a-1)}4
=\frac{3a^2-14a+13}{4}>s^2
\quad(a\ge13).
\tag{7}
\]

The strict difference is(a^2-6a+6)/2>0. Repaired kappa is at least Z, so its first full-span q also satisfies q>=s^2. The exact budget gaps are

\[
\begin{array}{ll}
\nu1:&q+k-s^2+s\lfloor s/2\rfloor>0,\\
\nu3:&q+k-s(s+1-\lfloor s/2\rfloor)>0.
\end{array}
\tag{8}
\]

For nu1 this follows from q>=s^2 and k>0. For nu3 it follows from the same bound and k+s(floor(s/2)-1)>0. Thus both orientations have a strictly positive actual width-one capacity throughout the bridge. This is independent of the remaining ceiling test.

## 5. Both bridge orientations and their strict switch

### Nu1 is the leading family

Let t=d and let the companion nu3 level be g=d-2. The source m=s+2q has k_1=(a+d)/4. Its next width has the same q in the nu3 coordinates. The direct companion satisfies

\[
k_3=k_1+s,\quad
Z_3(g)=Z_1(d)+3s+1-2k_1.
\]

The width-one candidate uses k_3+1 points beyond aq. Its strict ceiling condition is exactly

\[
gq<Z_3(g)
\iff q\le\left\lceil Z_3(g)/g\right\rceil-1.
\tag{9}
\]

At the next q the direct nu3 construction begins. The candidate is one point too large there and is replaced by the direct companion. The source surplus is itself critical throughout this bridge interval: subtracting2q from (9) gives its upper inequality in (6). Its lower inequality follows from the starting full-span q.

### Nu3 is the leading family

Let g=d and let the companion nu1 level be t=d-2. The source m=s+1+2q has k_3=(3a+d)/4. Its next width is s+2(q+1); the target index is q'=q+1. Here

\[
k_1=k_3-s-1,\qquad
Z_1(t)=Z_3(d)+(d+4s-1)/2.
\]

The width-one candidate again has one more mixed point than the direct companion. Its strict ceiling condition is exactly

\[
t(q+1)<Z_1(t)
\iff q\le\left\lceil Z_1(t)/t\right\rceil-2.
\tag{10}
\]

At the next source index, the following target has q'=ceil(Z_1(t)/t) and is supplied by the direct companion. Subtracting2q from the strict inequality gives the leading source's upper critical inequality. Thus no count or index is lost in the reverse orientation.

The ordinary starting point precedes these switches by the ordering of the corresponding thresholds C/d and C/(d-2); alternatively (7) gives a strict gap greater than one between the real block thresholds. For the repaired starts the exact checks are:

| a | Leading source q | Last source q using width one | First direct companion index |
|---:|---:|---:|---:|
|17|195|309|311 in nu1|
|21|263|368|369 in nu3|
|23|359|495|497 in nu1|
|29|576|740|742 in nu1|

For a15 the nu3 surplus-three source starts q204,m416. Its next-count slack is5q-595 with denominator4q+31, so width one works through q625. The nu1 surplus-one direct tail begins at index627,width1261. Hence it covers the next required odd width with no gap. Its source budget is q-23>0.

The leading parity is covered from its starting q onward by its leading interval and all smaller-surplus intervals. The other parity is covered first by (9) or (10), then by its direct intervals. This proves the all-width conclusions.

## 6. Uniform bounds and the coefficient3/2

For a standard leading level, delta is the largest odd integer at most a/3, hence

\[
\delta\ge(a-4)/3.
\]

Rounding the real threshold to the prescribed parity costs less than two. Therefore

\[
\begin{aligned}
L&<\frac{C/\delta-b}{2}+2\\
&\le\frac{3ab^2}{2(a-4)}-\frac b2+2\\
&=\frac32a^2-\frac a2+9+\frac{24}{a-4}.
\end{aligned}
\tag{11}
\]

The difference of2a^2 and the middle bound is

\[
\frac{a^3-3a^2-22a+24}{2(a-4)}
=\frac{(a-7)(a^2+4a+6)+66}{2(a-4)}>0.
\]

At the five exceptional starts, direct integer comparison gives L<2a^2 as well. This proves (1) for every odd a>=13.

For a>=21, the last three terms in (11) have negative sum, because a^2-22a+24>0 there. Thus every standard case in this range has L<3a^2/2. The repaired cases a21,a23,a29 also do, as do a17 with L399 and a19 with L541<541.5. This proves (2). The starts a13=258 and a15=416 are retained explicitly; no stronger bound for them is inferred from this inequality.

## 7. Example values and remaining scope

| a | Leading surplus | Regime | First q | Exact sufficient L |
|---:|---:|---|---:|---:|
|13|3|nu1|126|258|
|15|3|nu3|204|416|
|17|5|nu3, repaired core|195|399|
|19|5|nu1|266|541|
|21|7|nu1, repaired core|263|536|
|23|7|nu3, repaired core|359|730|
|25|7|nu1|461|934|
|27|9|nu1|456|925|
|29|9|nu3, repaired core|576|1167|
|31|9|nu1|710|1435|
|33|11|nu1|705|1426|
|35|11|nu3|849|1716|
|41|13|nu3|1179|2379|
|51|17|nu1|1776|3577|
|101|33|nu3|7449|14949|

The exact integer checker verifies the displayed cases, the five special gates, both bridge endpoints, the actual source slack, and representative large cases. It does not supply geometric ranks by arithmetic extrapolation.

The original assigned parent remains open. The exact anchor reduction still leaves widths below these starts as the first dimension varies. The separate intermediate graph-triple theorem supplies additional unbounded pre-tail families, but does not turn this remaining region into a finite global problem.
