# Every square width for first dimension thirteen

2026-12-07 JST. Computer-assisted mathematical theorem, with exact original local equations and an independent replay. No geometric Lean verification, official acceptance, or literature novelty is asserted.

## 1. Statement

For every integer `m>=13`, put

\[
R(m)=\left\lceil\frac{13m^2}{2m+11}\right\rceil.
\]

There are `R(m)` actual rank-one points whose three-arm tangent spaces span `C^13 tensor C^m tensor C^m`. Consequently the complex generic rank is `R(m)`. The precise bounded-factor predicate in the assigned parent also follows: the fixed factors may be taken in `Fin(26m^2+1)` before the universal target tensor is quantified.

The proof combines 21 new finite original-factor certificates, one new torus-stacked finite seed at width 258, the inherited odd grid at width 781, and the inherited universal width-two border. It proves every width for this first dimension. Unbounded odd first dimensions are not closed by this theorem.

## 2. Exact anchor reduction

Long division gives

\[
R(m)=\left\lceil\frac{13m}{2}-\frac{143}{4}
+\frac{1573}{4(2m+11)}\right\rceil.
\]

For each parity, `R(m)-13 floor(m/2)` is nonincreasing. The exact anchor set, consisting of 13,14 and the widths where `R(m)<R(m-2)+13`, is

\[
A_{13}=\{13,14,15,16,17,18,19,20,23,24,27,30,33,36,41,48,
55,66,83,108,153,258,781\}.
\]

This is the complete set. For even `m>=258`, the positive correction satisfies `1573<=3(2m+11)`, so the even parity correction has reached its permanent value `-35`. For odd `m>=781`, `1573<=2m+11`, so the odd correction is permanently `-29`. For the finitely many earlier widths the ceiling inequalities give precisely the displayed list; `check_anchors.py` independently verifies these inequalities using integers. Thus every nonanchor `m>=15` satisfies `R(m)=R(m-2)+13`.

The pinned universal width-two border theorem (research Git blob `8a13ad2749218954d25d2368d71983664490c57e`) proves the actual implication

\[
\operatorname{Spans}(13,n,n,R(n))
\Longrightarrow\operatorname{Spans}(13,n+2,n+2,R(n)+13).
\]

Its numerical threshold is satisfied because

\[
\frac{13n^2}{2n+11}-\frac{13(2n-11)}4
=\frac{1573}{4(2n+11)}>0.
\]

The old-span and border nonzero-minor opens intersect on the same actual old factors; old-block correction completes gluing. Induction from the 23 anchors proves all widths. This is an exact induction, not extrapolation from finitely many observed ranks.

## 3. Twenty-one original-factor finite certificates

For each listed width split both long spaces into `q` heads of dimension two and a common core of dimension `h`, where `h=6` at even widths and `h=7` at odd widths. There are 13 pure points per head and `k=R(m)-13q` common core marks. The actual marks are fixed across all heads.

The generator builds their complete core tangent matrix and computes its actual kernel `K`. In particular no independence assumption on the first vectors of all marks is used; the first certificate has 21 marks in first dimension 13. Each local matrix includes every first arm and both long arms of all pure points, plus all four mixed head arms of every core mark. Eliminating its literal border and substituting the SAME `K` gives the actual Schur equations. Their stack fills `K`.

| m | R | h | q | k | Core rank | dim K / stack rank | Slack |
|---:|---:|---:|---:|---:|---:|---:|---:|
|13|60|7|3|21|525|112|23|
|14|66|6|4|14|322|146|26|
|15|72|7|4|20|500|137|27|
|16|78|6|5|13|299|169|26|
|17|84|7|5|19|475|162|23|
|18|90|6|6|12|276|192|18|
|19|96|7|6|18|450|187|11|
|20|102|6|7|11|253|215|2|
|23|121|7|8|17|425|212|20|
|24|127|6|9|10|230|238|5|
|27|146|7|10|16|400|237|13|
|30|165|6|12|9|207|261|15|
|33|184|7|13|15|375|262|11|
|36|203|6|15|8|184|284|1|
|41|235|7|17|14|350|287|2|
|48|280|6|21|7|161|307|8|
|55|325|7|24|13|325|312|0|
|66|396|6|30|6|138|330|0|
|83|506|7|38|12|300|337|5|
|108|668|6|51|5|115|353|4|
|153|960|7|73|11|275|362|3|

All 361 local border matrices have full border rank (364 when `h=6`, 416 when `h=7`). All 21 stacks have full core rank at prime 1009. The generator had zero rank retries. The final slack is `R(2m+11)-13m^2`, certifying the exact count.

`independent_thirteen.py` imports no producer routines and trusts no saved kernel or Schur coefficients. It builds the literal derivative coefficients using Kronecker products and uses reversed column order and last pivots to recompute a different common kernel basis and the entire rank trace. It also checks all 12,214 ordered cross-head commutators on these SAME exported integer factors. For head `b`, these are

\[
L_b=X_b\operatorname{diag}(t_b)X_b^{-1},\qquad
M_b=X_b\operatorname{diag}(s_b)X_b^{-1},\qquad
\det[L_b,M_c]\ne0\quad(b\ne c).
\]

The conormal cross-head reconstruction lemma makes these the exact remaining homogeneous cross conditions. Mixed marks have no head coordinates, so their core arms do not reintroduce cross-head entries. A nonzero residue at any recorded prime certifies a nonzero rational determinant for the same integer factors. Thus when a cross determinant vanishes modulo 1009 and is certified at 1013, the conclusion is full rank over characteristic zero, not a claim of full global rank modulo 1009. Detailed per-pair primes and determinants are retained in the independent result file.

Exactly12,196 cross determinants were nonzero at1009; the remaining18 were nonzero at1013 on the same integer factors. All21 independently recomputed core and Schur ranks passed. The compact certificates retain all actual first bases, slopes, tails and marks. They omit reproducible large intermediate matrices. Each seed's coefficients lie in `{0,...,1008}`, already inside its exact required factor bound.

## 4. New optimal three-row torus seed at m=258

Take `a=13,h=6,k=4`, with the four coordinate marks `(e_l,e_l,e_l)`, `0<=l<4`. Their core kernel is the coordinate subspace

\[
\mathcal I=\{(i,j,l): j=l<4\text{ is forbidden},\quad
i<4\Rightarrow j\ne i,\ l\ne i\}.
\]

It has dimension 376: `13*6^2-4*(13+2*6-2)=376`. A local block has border dimension364 and exactly three Schur rows, since its total tangent row rank is at most `13*(13+2*8-2)+4*4=367`. The actual saved block attains this bound modulo1009.

Order surviving coordinates by the additive integer weight

\[
\lambda_{ijl}=36i+6j+l.
\]

The saved actual `3 by 376` Schur matrix `S` has nonzero determinant on each of its first125 consecutive groups of three columns, and its final column is nonzero. This was independently reconstructed coefficient by coefficient from the original local equations, using reverse-order border elimination. The 125 determinant residues and the selected final entry are in `independent_torus13_results.json`; the source witness is `torus13_certificate.json`.

Here is the exact torus-stacking argument, including the incomplete last group. Form126 blocks `S diag(epsilon^(b lambda))`, `b=0,...,125`, retaining all three rows in the first125 blocks and a nonzero selected row in the final block. Expanding its `376 by 376` determinant by row blocks, the UNIQUE highest exponent allocates the smallest three weights to block0, the next three to block1, and so on, with the largest one weight allocated to the last one-row block. Swapping an inverted allocation strictly increases the exponent. Its coefficient is the product of the125 certified three-column minors and the final nonzero entry. Therefore the determinant polynomial is nonzero.

These diagonal transformations are actual transformations of the three tensor factors and preserve the coordinate marks projectively. They therefore generate actual head blocks on the same fixed core. The nonzero stack minor extends to the unrestricted actual head parameter space. Its open intersects every cross-head commutator open there, giving a genuine global full-span configuration. No claim that arbitrary correlated residual planes are independent is used.

With126 heads, `m=6+2*126=258` and `r=13*126+4=1642`. Its slack is exactly2, so it is the critical count. This improves the prior certified both-parity onset for `a=13` from758 to258: even widths follow by width-two propagation, the width-one ceiling gate bridges odd widths259 through779, and the old odd grid starts781. For the complete theorem here the explicit anchor induction already suffices.

## 5. The inherited last odd anchor

The uniform odd-grid proof, Git blob `903041c9b891409b5763a54354e3908e60b0d61e`, gives `d=11,g=71,a=d+2=13,m=dg=781,r=g^2=5041`. Its equality is `13*781^2=5041*(2*781+11)`. This is the last odd anchor. The other 22 anchors have the direct certificates or the actual torus proof above, so the auxiliary-arm lemma is unnecessary for this theorem.

## 6. Bounded witnesses and verification scope

For each arbitrary width the actual full-rank Jacobian has a nonzero maximal minor, an integer polynomial of total degree at most `26m^2`. The product-grid root bound gives a nonzero value with every factor coordinate in `{0,...,26m^2}`. Thus the required fixed `Fin(26m^2+1)` factors exist in the original quantifier order. The standard dimension bound for the sum parametrization supplies the matching lower bound for generic rank.

The finite certificates and torus seed use exact arithmetic. No dense global Jacobian computation is claimed here; the literal local equations, common computed core, actual Schur stack and the same-factor cross-head determinants are an exact elimination of the original global conormal. No arbitrary-dimensional minor theorem is inferred from the single `a=13` torus witness. Geometric Lean formalization and the remaining odd first dimensions of the original parent remain open.

## 7. Reproduction

From this directory, with Python and NumPy:

```sh
OPENBLAS_NUM_THREADS=1 python -u torus_13.py
OPENBLAS_NUM_THREADS=1 python -u independent_torus13.py
OPENBLAS_NUM_THREADS=1 python -u close_thirteen.py
python compact_thirteen.py
OPENBLAS_NUM_THREADS=1 python -u independent_thirteen.py
python check_anchors.py
```

For verification of already saved compact factors, only the two independent scripts and `check_anchors.py` are needed; regenerating the much larger intermediate producer matrices is optional.

Primary general references remain Friedland, *On the generic and typical ranks of 3-tensors*, arXiv:0805.3777, and Abo–Ottaviani–Peterson, *Induction for secant varieties of Segre varieties*, arXiv:math/0607191. This note's new conclusions are proved by the constructions above and the pinned inherited dependencies, not attributed to those papers as if already stated there.
