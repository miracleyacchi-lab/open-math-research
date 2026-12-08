# A both-parity tail with leading coefficient one

2026-12-08 JST. The geometric input is the actual full-surplus detector theorem in `../core/EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md`, together with the exact pair-core theorem in `../sources/RESTRICTED_CORE_WITH_DEPENDENT_FIRST_FACTORS.md`. The main result below uses each parity directly. A separately identified optional improvement uses the inherited width-one border.

## 1. The direct two-parity theorem

Let a>=17 be odd and put

\[
s=(a-1)/2,\quad C=a(a-2)^2,\quad
h_1=s,\quad h_3=s+1.
\]

Define the following integer core thresholds:

\[
\boxed{B_1=\max\left(3,
\left\lceil\frac{7+\sqrt{24a-87}}8\right\rceil\right),}
\]
\[
\boxed{B_3=\max\left(4,
\left\lceil\frac{15+\sqrt{56a-23}}8\right\rceil\right).}
\tag{1}
\]

For nu in {1,3}, let Gamma_nu be the largest positive integer satisfying

\[
\boxed{\Gamma_\nu=-a\nu\pmod4,\qquad
\Gamma_\nu\le h_\nu-B_\nu.}
\tag{2}
\]

Equivalently, with c_nu=h_nu-B_nu and r_nu the residue of -a*nu in {1,3},
Gamma_nu=c_nu-((c_nu-r_nu) mod4). These caps are positive for every odd a>=17. Put

\[
\boxed{M_\nu=h_\nu+
2\left\lceil\frac{C-\Gamma_\nu(2a+\nu-4)}{4\Gamma_\nu}\right\rceil,
\qquad M=\max(M_1,M_3).}
\tag{3}
\]

**Theorem.** For every integer m>=M,

\[
\boxed{\operatorname{Spans}(a,m,R_a(m)),\qquad
R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil.}
\tag{4}
\]

Here Spans means surjectivity of the original tangent map at the stated number of actual triples. More precisely, the parity m=h_nu modulo two is covered from M_nu onward. Thus both parities in (4) are supplied directly; no width-one theorem is needed for (4).

The same formulas also work at a13, where both caps are positive. At a15 the displayed conservative nu3 root gives no positive cap; the previously proved start m>=416 remains available. This is a limitation of the deliberately simple sufficient root in (1), not a claim of failure of the new detector at a15.

These sufficient thresholds satisfy

\[
\boxed{M_1=a^2+\sqrt{3/2}\,a^{3/2}+O(a),\qquad
M_3=a^2+\sqrt{7/2}\,a^{3/2}+O(a),}
\]
\[
\boxed{M=a^2+\sqrt{7/2}\,a^{3/2}+O(a).}
\tag{5}
\]

This improves the leading coefficient of the inherited all-width tail to one. It does not assert an all-width start of a^2+O(a), nor does it settle m=a^2.

## 2. Every geometric gate behind the roots

For a chosen positive odd surplus gamma of the proper congruence class, set

\[
h=h_\nu,\quad k=(a\nu+\gamma)/4,
\quad p=a-\gamma,\quad b=h-\gamma.
\]

The new actual detector theorem works in both regimes when gamma<=s-3. Its proof includes the ordinary slice-count gate and, in nu3, the common-reserve E-variable incidence argument. The old interpolation degree condition is retained.

The exact pair-core theorem requires

\[
T=\max(2,\lceil2k/p\rceil)\le b,
\qquad b^2-k\ge T(b-1).
\tag{6}
\]

Under (6), the generic restricted core has its exact expected dimension

\[
Z=ah^2-k(a+2h-2),
\]

and the full-surplus detector theorem gives full span whenever gamma*q>=Z, with m=h+2q and r=aq+k. The product-span and central-rank opens intersect the detector opens in the same restricted actual-factor space, as proved in the cited geometric input.

In nu1, gamma<=s-3 implies T=2. Substitution of gamma=s-b gives

\[
k=(3a-1-2b)/8,
\qquad b^2-k\ge2(b-1)
\iff 8b^2-14b+17-3a\ge0.
\]

The root B1 in (1), together with b>=3, is exactly a sufficient integer threshold for these inequalities.

In nu3, gamma<=s-3 implies T<=4. Now

\[
k=(7a+1-2b)/8,
\qquad b^2-k\ge4(b-1)
\iff 8b^2-30b+31-7a\ge0.
\]

The root B3 and b>=4 therefore imply (6). This may be conservative when the actual T is two or three, but is uniform and explicit.

The caps are positive for a>=17. Indeed evaluating the two quadratics at b=(a-7)/2 and b=(a-5)/2 gives respectively 2(a^2-19a+82) and 2(a^2-21a+78), both positive at a17 and increasing thereafter. Thus each permitted cap interval contains its required residue one or three.

Decreasing gamma by four increases p and b by four and decreases k by one. The integer T cannot increase. If (6) holds at one level, the margin with the old T increases by 8b+17-4T>0 at the next level. The degree and detector-cost gates also improve. Hence every smaller positive surplus of the same congruence class is valid. This monotonicity is essential for an all-width conclusion.

## 3. Exact critical counts and threshold rounding

At m=h+2q and r=aq+k, define E_nu=2a+nu-4. Direct algebra gives

\[
4Z=C-\gamma E_\nu,
\qquad r(a+2m-2)-am^2=\gamma q-Z.
\tag{7}
\]

The exact critical-count criterion is

\[
\boxed{0\le\gamma q-Z<4q+E_\nu,}
\]

or equivalently

\[
\boxed{(\gamma-4)(a+2m-2)<C\le\gamma(a+2m-2).}
\tag{8}
\]

The first width M_nu in (3) has q=ceil(Z/Gamma_nu). Its slack is below Gamma_nu, while its tangent denominator exceeds Gamma_nu, so its point count is exactly critical. For a convenient bound, Gamma_nu<a/2 gives

\[
\frac{Z}{\Gamma_\nu}
>\frac{(a-2)^2}{2}-\frac{2a-1}{4}>s^2
\quad(a\ge7).
\tag{9}
\]

At larger widths of the same parity, the critical surplus is the least integer in its fixed residue class above C/(a+2m-2). It cannot increase, so it never exceeds Gamma_nu. Section2 supplies its geometric gates, and (7) gives gamma*q>=Z automatically. This proves the entire parity tail, rather than extending a fixed mixed count beyond its valid critical interval.

Finally B1=sqrt(3a/8)+O(1), B3=sqrt(7a/8)+O(1), and the residue rounding costs at most three. Thus Gamma_nu=a/2-c_nu*sqrt(a)+O(1), with c1=sqrt(3/8), c3=sqrt(7/8). Substituting in the real threshold C/(2Gamma_nu)-(a-2)/2 and rounding to the required parity, at cost less than two, proves (5).

## 4. A simpler explicit common bound

For every odd a>=101, let u=ceil(sqrt(a)). Then

\[
\boxed{m\ge a^2+4au+4a\quad\Longrightarrow\quad
\operatorname{Spans}(a,m,R_a(m)).}
\tag{10}
\]

This consequence can be proved directly, with no square-root root rounding or width-one transfer. Put M0=a^2+4au+4a and D0=2M0+a-2. Since u^2<=a+2u-2 and u>=11,

\[
\begin{aligned}
(a-2u-13)D_0-2C
&=a\{4au-9a-16u^2-122u-127\}+4u+26\\
&\ge a\{u(4a-154)-25a-95\}+4u+26\\
&\ge a(19a-1789)+4u+26>0.
\end{aligned}
\]

The factor a-2u-13 is positive in this range. For any m>=M0, the critical surplus satisfies

\[
\gamma<\frac C{a+2m-2}+4
<s-u-2,
\qquad\text{hence}\quad\gamma\le s-u-3.
\]

Choose h=s or s+1 according to the parity of m. Then b>=u+3, gamma<=s-3, T<=4, and k<7a/8. Consequently

\[
b^2-k-4(b-1)>(b-2)^2-7a/8
\ge(u+1)^2-7a/8>0.
\]

Every detector and exact-core hypothesis holds. The critical surplus identity then proves (10) directly for both parities.

## 5. Optional improvement using the already proved width-one border

This section is separate from the main direct theorem. The width-one statement is pinned in `../sources/PREVIOUS_PROOF.md`, equation (18): if r>=s(m-floor(s/2)), full span at (a,m,r) gives full span at (a,m+1,r+s+1).

The two cap residues differ by two. Let G be the smaller of Gamma1,Gamma3, let delta=G+2, and take as the leading regime the one having the larger cap. Its cap is at least delta. Both this surplus and the opposite surplus G satisfy all gates of Section2. Define

\[
\boxed{L=h_{\rm lead}+2\left\lceil
\frac{C-\delta E_{\rm lead}}{4\delta}\right\rceil.}
\tag{11}
\]

Here write Z_nu(d)=(C-d*E_nu)/4. Then the inherited width-one theorem proves full span at the critical rank for **every m>=L**. Equation (9) gives q>s^2. The exact width-one budget gaps are q+k-s*ceil(s/2) in nu1 and q+k-s*ceil(s/2)-s in nu3; both are strictly positive. If nu1 leads, the target has the same q and its border count is critical exactly while

\[
Gq<Z_3(G).
\]

At the next q the direct nu3 construction starts. If nu3 leads, the target index is q+1 and the corresponding condition is

\[
G(q+1)<Z_1(G).
\]

At the next source index its target is the first direct nu1 width. These strict inequalities follow by substituting the candidate r+s+1 in the original critical ceiling. The companion direct count is exactly one below that candidate. Its negative slack is greater than minus its denominator, by the source's nonnegative slack and the identities

\[
Z_3(G)-Z_1(\delta)=(E_3-\delta)/2,
\quad Z_1(G)-Z_3(\delta)=(\delta+E_1)/2.
\]

Thus the displayed strict inequalities supply the upper critical gate, and the lower gate has not been omitted. At the switch that candidate is one point too large and must be replaced by the direct construction. No interval is lost: the real companion block threshold exceeds the leading threshold by C/(2G*delta) minus or plus one half, in particular by more than two here. Subtracting 2q in the corresponding strict inequality also supplies the leading count's upper critical gate throughout the bridge; its lower gate follows from q>=ceil(Z_lead/delta). All later leading widths use the decreasing surplus levels from Section2.

The exact upper endpoints are ceil(Z3/G)-1 when nu1 leads and ceil(Z1/G)-2 when nu3 leads. The full prior bridge derivation is also pinned in `../sources/PREVIOUS_QUADRATIC_ARITHMETIC.md`.

This optional L has the same leading asymptotic coefficient and may reduce the integer starting width materially. The accompanying checker reports M1,M3,M,L and the previous sufficient start separately; it never presents a smaller sufficient start as a proven first nondefective width.


## 6. Exact direct-threshold comparison

The following are the primary direct thresholds of (3), computed with integer square-root ceilings. The previous L is the sufficient start in the pinned `../sources/PREVIOUS_QUADRATIC_ARITHMETIC.md`. The comparison does not claim these are the first nondefective widths or that no other prior family covers a listed format.

| a | Gamma1 | Gamma3 | M1 | M3 | M=max(M1,M3) | Previous L |
|---:|---:|---:|---:|---:|---:|---:|
|101|43|37|11462|13329|13329|14949|
|151|65|59|25713|28336|28336|34135|
|201|87|85|45648|46723|46723|59302|
|501|235|225|265176|276973|276973|373252|
|1001|479|469|1042298|1064533|1064533|1499499|
|10001|4935|4905|101301992|101921605|101921605|149994999|

The optional width-one values are reported separately in `OPTIONAL_BRIDGE_TABLE.md`; they are not substituted into the primary M column. Exact replay data are in `COEFFICIENT_ONE_CONTROLS.json`, produced by `check_coefficient_one_tail.py`.
