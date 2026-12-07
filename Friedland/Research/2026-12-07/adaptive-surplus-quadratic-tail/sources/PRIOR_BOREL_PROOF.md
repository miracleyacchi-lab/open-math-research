# Uniform optimal three-row stacking and the final even square anchor

2026-12-07 JST. Paper proof supported by fixed exact integer/rational certificates. This note concerns the original literal three-arm tangent map over the complex numbers. It is not a Lean proof or an official submission acceptance.

## 1. Exact target and principal theorem

Let `A,B,C` have dimensions `a,m,m`. For fixed actual factor triples `P_t=(x_t,y_t,z_t)`, `1<=t<=r`, define

\[
J_P((u_t,v_t,w_t)_t)
=\sum_{t=1}^r\bigl(u_t\otimes y_t\otimes z_t
+x_t\otimes v_t\otimes z_t
+x_t\otimes y_t\otimes w_t\bigr).
\tag{1}
\]

Write `Spans(a,m,m,r)` when some such **fixed** factors make (1) surjective onto `A tensor B tensor C`. The factors are chosen before the arbitrary output tensor. Put

\[
R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil,
\qquad
M_e(a)=2\left\lceil
\frac{a(a-2)^2-3(a-2)}{12}
\right\rceil.
\tag{2}
\]

**Main theorem.** For every odd integer `a>=13` and every integer `m>=M_e(a)`,

\[
\operatorname{Spans}(a,m,m,R_a(m)).
\tag{3}
\]

Both width parities are included. Consequently the complex generic tensor rank in these formats is exactly `R_a(m)`. Moreover, the fixed factors in (1) may be chosen with all coordinates in `{0,...,2am^2}`, as required by the original assigned bounded-factor parent.

The threshold (2) is the **last even width-two anchor**, already identified arithmetically in the prior seed-reduction theorem. It is asymptotic to `a^3/6`. The previous general both-parity grid onset was asymptotic to `a^3/2`. This is a uniform arbitrary-first-dimension theorem; it does not settle the earlier anchors `a<=m<M_e(a)`. The previously established all-width small-axis results remain separate inputs and are not needed to prove (3).

The exact original parent remains

`Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2`.

Its original exclusions and ordered-square assumptions are preserved. The file `sources/ASSIGNED_PARENT_CONTEXT.lean` is an unchanged copy of the parent source, Git blob `bc73a94c5ea4f7cc354ad490763be63b21276e26`. No unaccepted PR child replaces it.

## 2. The stronger internal rank theorem

For every integer `u>=3`, use one of the following two constructions:

| Regime | `a` | core width `h` | shared core marks `k` | free modes per scalar slice `nu` | core dimension `Z` |
|---|---:|---:|---:|---:|---|
| I | `4u+1` | `2u` | `u+1` | `1` | `16u^3-4u^2-7u+1` |
| II | `4u+3` | `2u+2` | `3u+3` | `3` | `16u^3+20u^2+u-3` |

In both regimes `nu=2h-a+2`, `4k-a nu=3`, and `h` is even. For `q>=1` put

\[
m=h+2q,\qquad r=aq+k.
\tag{4}
\]

There are `q` width-two heads in each long factor, `a` pure points per corresponding head pair, and the same `k` mixed points supported in the common `h`-square core. Each pure block is allowed an arbitrary first-factor basis. Every point contributes all three actual arms of (1).

**Optimal rank theorem.** For generic actual factors in this construction, the full conormal has dimension

\[
\boxed{\max(0,Z-3q).}
\tag{5}
\]

Equivalently, after the exact elimination of the pure equations and common mixed core arms, the actual `q` Schur maps have joint rank `min(3q,Z)` on their single common core space. This resolves the simultaneous-three-row question in these two regimes. It does not assert that arbitrary abstract residual planes can be selected independently.

The proof of (5) occupies Sections 3–8. Section 9 proves both parities in (3).

## 3. Inherited exact elimination, with the actual correction terms

The pinned dependency `sources/EXTENDED_CORE_BORDER_AND_SCHUR.md` proves the following literal reduction. In one block, use its pure first vectors as a basis and write the long factors as `(1,t_i,Y_i)` and `(1,s_i,Z_i)`. After the two own long arms, a conormal slice has the form

\[
\begin{aligned}
H_i(y,z)={}&F_i(y'-y_0Y_i,z'-z_0Z_i)\\
&+(y_1-t_i y_0)p_i(z'-z_0Z_i)\\
&+(z_1-s_i z_0)q_i(y'-y_0Y_i)\\
&+c_i(y_1-t_i y_0)(z_1-s_i z_0).
\end{aligned}
\tag{6}
\]

The first arms at other pure points impose

\[
p_i\!\left(\frac{Z_j-Z_i}{s_j-s_i}\right)
+q_i\!\left(\frac{Y_j-Y_i}{t_j-t_i}\right)+c_i
=-F_i\!\left(\frac{Y_j-Y_i}{t_j-t_i},
\frac{Z_j-Z_i}{s_j-s_i}\right).
\tag{7}
\]

Their homogeneous row rank is `a-1`, leaving `nu=2h-a+2` free modes per scalar slice. A mixed point with first coordinates `xi_i` and core factors `y,z` imposes four head equations:

\[
\sum_i\xi_i p_i(z)=0,
\quad
\sum_i\xi_i[t_i p_i(z)+F_i(Y_i,z)]=0,
\]
\[
\sum_i\xi_i q_i(y)=0,
\quad
\sum_i\xi_i[s_i q_i(y)+F_i(y,Z_i)]=0.
\tag{8}
\]

The same mixed first vector is used in every block, expressed in that block's actual pure basis. The core-tail terms in (8) are essential.

After all mixed core arms, let `K` be the fixed core conormal. On the full homogeneous-rank open, (7)–(8) leave exactly three equations on `K` per head block. Different heads have separate pure parameters but the same mixed factors. Cross-head entries are uniquely reconstructed when their actual commutators are invertible; these conditions are nonempty polynomial opens on the unrestricted pure-basis/slope parameter spaces. Nonzero tails change the right sides but not those cross-head coefficient matrices.

For the new argument it is crucial to prove homogeneous injectivity on the **smaller restricted mark space** used below. The old unrestricted open alone would not imply that. The finite detectors in Section 6 establish it directly.

## 4. Three unused directions preserve the exact core dimension

Fix codimension-three subspaces `A_0,B_0,C_0` of the three core factors, and restrict all shared mixed points to

\[
x_l\in A_0,\quad y_l\in B_0,\quad z_l\in C_0.
\tag{9}
\]

This parameter space is irreducible. The first vectors can be independent because `k<=a-3` in both regimes. The products `y_l tensor z_l` can be independent as well.

For each label `l`, project the other marked products modulo the full `h`-square matrix tangent at `(y_l,z_l)`. On `B_0 tensor C_0` that quotient is

`(B_0/<y_l>) tensor (C_0/<z_l>)`,

of dimension `(h-4)^2`. The generic images of the other `k-1` products are independent whenever `k-1<=(h-4)^2`. This holds in Regime I because `u<=(2u-4)^2` for `u>=3`, and in Regime II because `3u+2<=(2u-2)^2` for `u>=3`. For each label, product-basis choices exhibit nonempty opens; their finite intersection is nonempty.

Thus the span of the marked products meets each matrix tangent only in its own radial line. The mixed first arms impose `ak` independent constraints. Each pair of mixed core long arms contributes `2h-2` additional dimensions modulo those first arms. Independent mixed first vectors make these contributions a direct sum. Therefore

\[
\dim K=a(h^2-k)-2k(h-1)=Z,
\tag{10}
\]

with exactly the values in the table. The restriction (9) has not increased the conormal dimension relative to generic unrestricted marks.

Let `alpha_0,alpha_1,alpha_2`, `beta_0,beta_1,beta_2`, and `chi_0,chi_1,chi_2` be bases of the three annihilators. Every tensor in their `3 by 3 by 3` product lies in `K`, for every mark tuple satisfying (9).

## 5. Borel fixed points reduce all residual three-planes to six tests

For fixed marks and an admissible pure block `p`, write `S_p:K->Q_p` for the intrinsic Schur map, whose target has dimension three. The target is the quotient by the homogeneous strip image; no particular elimination chart is built into the definition.

Inside the projective Grassmannian `Gr(3,K)`, define the universally bad locus

\[
\mathcal B=\{V:\operatorname{rank}(S_p|_V)\le2
\text{ for every admissible }p\}.
\tag{11}
\]

For fixed `p` the rank condition is closed, so their intersection is closed and projective. Consider in each factor the group fixing its restricted subspace pointwise and acting triangularly on a chosen three-dimensional complement, including all shears from the complement into that subspace. Their product `G` is connected, solvable and affine. It fixes all mixed factors, preserves `K`, and preserves the full actual pure-block family. Consequently it preserves (11).

The Borel fixed-point theorem implies that a nonempty (11) contains a `G`-invariant three-plane. The precise external input is the standard theorem for a connected solvable affine algebraic group acting on a nonempty projective variety; see Milne, *Algebraic Groups and Arithmetic Groups*, Theorem 21.6, or *Algebraic Groups*, 2022 corrected edition, Corollary 17.3. Both sets of hypotheses hold over the complex numbers here.

Such an invariant three-plane must lie wholly in the unused `3 by 3 by 3` dual product. Indeed, if `F` in it has a nonzero contraction `F(x,-,-)` with `x in A_0`, the shear `g=I+x lambda` gives

`(g^*-I)F=lambda tensor F(x,-,-)`

for every `lambda in Ann(A_0)`. These span three independent tensors annihilating `A_0`, while `F` itself does not. This would force dimension at least four. Repeat in the other two factors.

On the unused product, the diagonal torus has distinct coordinate weights, and triangular invariance makes the coordinate support a lower order ideal. There are exactly six order ideals of cardinality three. With `ijk=alpha_i beta_j chi_k`, they are

| Type | Three basis tensors |
|---|---|
| AA | `000,100,200` |
| BB | `000,010,020` |
| CC | `000,001,002` |
| AB | `000,100,010` |
| AC | `000,100,001` |
| BC | `000,010,001` |

Therefore, actual block rank three on each of these six fixed planes excludes every possible fixed point of (11), and proves that (11) is empty. Every residual subspace `V` then admits a block of rank `min(3,dim V)`: restrict to a three-plane if its dimension is larger, or extend it to one if its dimension is smaller.

The complete argument, including row-chart invariance and the common-mark open intersection, is in `literature/BOREL_SIX_PLANE_REDUCTION.md`. It is stronger than a statement that the union of row spaces spans `K*`.

## 6. Two fixed gadgets detect all six types in every dimension

Write `a=2s+1`. Regime I has `s=2u>=6,h=s`; Regime II has `s=2u+1>=7,h=s+1`. Use distinct positive nodes `t_i`, second slopes `t_i^2`, and actual tails

\[
Z_i=(t_i^3,\ldots,t_i^{s+1};t_i;0),
\qquad
Y_i=(t_i^{s+1},\ldots,t_i^{2s-1};t_i^3;0).
\tag{12}
\]

The zero extra coordinate occurs only in Regime II. The distinguished preceding coordinate is called `star`. Select `beta_0,beta_1,beta_2` by the `Y` powers `(s+1,s+2,s+3)`, and `chi_0,chi_1,chi_2` by the `Z` powers `(4,6,5)` in that order.

The scalar interpolation functional annihilating the reserved homogeneous columns has

\[
\ell(X^d)=
\begin{cases}
1&d=0,\\-t&d=1,\\0&2\le d\le s,\\
(-1)^{d-s-1}t^d&s+1\le d\le2s-1.
\end{cases}
\tag{13}
\]

It follows that the exact starred relations for the five relevant tensor forms have the inhomogeneous terms

\[
\alpha_i t_i^s,\quad\alpha_i t_i^{s+1},\quad
\alpha_i t_i^{s+2},\quad2\alpha_i t_i^{s+2},\quad
\alpha_i t_i^{s+1},
\tag{14}
\]

respectively. In each relation `q_i(star)=t_i^{-3}p_i(star)` plus the displayed term. The largest polynomial degree used is `s+5<=2s-1`; no dependence on an unproved interpolation remainder enters. All selected coordinates exist for `s>=6`.

The marks in the finite gadget have long factors supported on `star` (Regime I) or on `star,E` (Regime II). Hence the core-tail corrections in (8) vanish on these particular test tensors. They remain present in the raw equations and in the independent literal checker.

Two finite integer datasets specify every factor:

| Dataset | Base slices `a_0` | Base marks `k_0` | Homogeneous matrix | Left-kernel dimension | Exponent range |
|---|---:|---:|---|---:|---|
| `geometry/nu1_uniform_gadget.json` | 13 | 4 | `16 by 13` | 3 | all `s>=6` |
| `geometry/nu3_uniform_gadget.json` | 15 | 12 | `48 by 45` | 3 | all `s>=7` |

Let their actual first-mark matrix be `X`, and let the three columns of `A` be independent covectors with `X^T A=0`. Let `H` be the actual homogeneous mixed-head matrix after (7), with its `p_i(star)` columns rescaled by the nonzero integers `t_i^3`. Let `L` be its exact three-row left kernel. The exact inhomogeneous coefficient matrix `Q` has only mixed q-head entries, namely `x_il y_l*` and `x_il t_i^2 y_l*`. Put `B=LQ`.

By (14), the six determinant tests reduce to four families

\[
\det\bigl(B\operatorname{diag}(t_i^s)C\bigr),
\tag{15}
\]

where `C` is respectively

`[alpha_0,alpha_1,alpha_2]`,
`[alpha_0,t alpha_0,t^2 alpha_0]`,
`[alpha_0,alpha_1,t alpha_0]`, or
`[alpha_0,alpha_1,t^2 alpha_0]`.

The BB, CC and BC cases agree with the second family up to a nonzero factor and column permutation; the AC case includes an additional factor two.

### Why these finite data prove every exponent

Cauchy–Binet expands (15) exactly as

\[
D(s)=\sum_b c_b b^s,\qquad c_b\in\mathbb Z,
\tag{16}
\]

with positive bases `b=t_i t_j t_l`. Equal bases are collected before testing. For the largest base `b_max` with nonzero coefficient, the certificate verifies at an explicit integer `s_0` that

\[
|c_{b_{\max}}|b_{\max}^{s_0}
>\sum_{b<b_{\max}}|c_b|b^{s_0}.
\tag{17}
\]

After division by `b_max^s`, every competing ratio decreases as `s` increases. Thus (17) proves `D(s)!=0` for every integer `s>=s_0`. The finitely many earlier exponents in the stated range are evaluated exactly.

The verified cutoffs are

| Regime | Largest base | AA | BB | AB | AC |
|---|---:|---:|---:|---:|---:|
| I | `11*12*13=1716` | 6 | 6 | 6 | 6 |
| II | `13*14*15=2730` | 7 | 14 | 15 | 15 |

Regime II additionally checks 23 exact nonzero values before these cutoffs. This is a proof for every exponent in the infinite ranges, not extrapolation from a finite list of first dimensions.

### Padding to arbitrary u

For each increase `u -> u+1`, append four pure first-coordinate slices. In Regime I append one star mark on their sum; in Regime II append that star mark and two `E` marks pairing the four slices. Extend the three `alpha` covectors by zero. Every appended homogeneous matrix is square and invertible at distinct positive nodes. The starred four-column determinant is, up to a nonzero scale, a Vandermonde times the positive elementary symmetric polynomial of degree three; the `E` pairs use two distinct slopes.

The mixed-head homogeneous matrix is block diagonal after radial elimination. The new right sides of the seven detector tensors vanish on all padded slices. Equation (13) holds in the full enlarged radial system, so padding does not silently change the base relations. Hence the same three surplus equations and all six determinants survive for every `u>=3`.

The complete scalar proof is `root/UNIFORM_INTERPOLATION_IDENTITY.md`; the fixed data and their reproducible exact verifiers are in `geometry/` and `audit/`.

## 7. Same restricted marks, then unrestricted actual factors

At the displayed special marks the products can repeat, so their core dimension need not yet be `Z`. This is repaired in the correct parameter space.

The homogeneous full-rank minor and each of the six augmented full-rank minors are nonzero polynomials after fixed denominators are cleared. All their test tensors annihilate every mark tuple in (9). These nonempty opens therefore coexist with the exact-core-rank open of Section 4 **inside the same irreducible restricted mark space**. The pure block coordinates may be fixed at the displayed detector values during this intersection.

Choose one common tuple there. It simultaneously has core dimension `Z` and all six actual detectors. The Borel criterion then applies with that tuple held fixed throughout every subsequent block choice.

For any fixed `q`, successively choose blocks giving rank three on the residual core until it has dimension below three, then kill its remaining dimension. This gives a genuine nonzero stack minor of rank `min(3q,Z)`. Intersect its nonempty open with all cross-head commutator opens in the unrestricted actual pure-parameter product. The original conormal is exactly the common Schur kernel, so its dimension is at most the expression in (5).

The parameter-count lower bound is the opposite inequality. Indeed each point contributes at most `a+2m-2` independent tangent directions, and direct algebra gives

\[
am^2-(aq+k)(a+2m-2)=Z-3q.
\tag{18}
\]

Therefore (5) is equality. The finite nonzero original rank minor extends from the restricted common-mark specialization to the unrestricted actual-factor space. No assertion that the restricted parameter family itself is dense is needed.

## 8. Exact verification and its scope

The fixed certificate checker reconstructs `H,Q` from the actual factor arrays, checks `LH=0`, `B=LQ`, `X^T A=0` exactly, and proves the required homogeneous and kernel ranks. It recomputes all coefficients in (16), every dominance inequality and each pre-cutoff value.

A separately implemented audit reconstructs the rational homogeneous system from the factors, computes a new left kernel by reverse-column Fraction elimination, and expands all six tests rather than trusting the saved four-family output. Thus the second replay does not import or assume the producer's stored `H,L,B`.

The root literal-equation control `root/verify_literal_uniform.py` builds (7) before divided-difference elimination and all four equations (8) directly. For `u=3,4` in both regimes and primes `1009,1013`, it verifies homogeneous ranks `169,289,255,399` and all six augmented ranks in each configuration: 8 configurations and 48 augmented-rank tests. These are checks of the actual local equations and the first nontrivial padding, not dense global Jacobians at the large threshold widths.

The arbitrary-dimensional conclusion rests on Sections 4–7 and the infinite-exponent proof (17). The finite modular controls are additional exact consistency checks. The construction supplies existence of global full tangent rank; it does not claim that a dense global matrix at, for example, `(15,416,416)` was numerically materialized.

## 9. From optimal even stacking to every width

Put `q_0=ceil(Z/3)`. Equation (5) gives full span for every even width `m=h+2q`, `q>=q_0`. Its slack is

`(aq+k)(a+2m-2)-am^2=3q-Z`,

which is nonnegative and strictly smaller than `a+2m-2`. Thus this point count is exactly `R_a(m)`. Expanding either row of the table gives

\[
h+2\lceil Z/3\rceil=M_e(a).
\tag{19}
\]

The prior actual width-one border theorem, copied in `sources/WIDTH_ONE_BORDER_AND_BOTH_ODD_TAILS.md`, states that for `a=2v+1`, `m>=a`,

\[
r\ge v(m-\lfloor v/2\rfloor)
\quad\Longrightarrow\quad
\operatorname{Spans}(a,m,m,r)
\Longrightarrow
\operatorname{Spans}(a,m+1,m+1,r+v+1).
\tag{20}
\]

The actual span and border determinants meet on the same old-factor parameter space, so (20) uses a legitimate common assignment. Its point count must still pass the exact ceiling gate.

For Regime I, the width-one budget surplus is `q-2u^2+u+1`, positive for `q>=q_0`. The next odd slack is

`5q-Z+4u+2`,

and lies below its denominator `4q+8u+1` exactly when `q<=Z+4u-2`. This bridges all odd widths through `M_o(a)-2`, where

\[
M_o(a)=\frac{a(a-2)^2-(a-2)}2.
\tag{21}
\]

For Regime II, the budget surplus is `q-2u^2-2u+1`, again positive from `q_0`. The next odd slack is `5q-Z+4u+5`, below its denominator `4q+8u+7` exactly when `q<=Z+4u+1`. This again ends at `M_o(a)-2`.

The pinned odd-grid theorem and width-two/width-one continuation supply every width from `M_o(a)` onward. Alternatively, the inherited `nu=1,gamma=1` family theorem and the new `audit/A1MOD4_NU3_FAMILY_SPAN.md` give the same exact odd boundary. At the switch the old width-one candidate becomes one point too large, and the direct odd construction uses the required smaller count. There is no missing odd width and no unnoticed ceiling overcount.

All algebraic inequalities and gates are proved for arbitrary `u` in `audit/OPTIMAL_STACK_PARITY_GATES.md`. Together with (19), this proves (3).

## 10. Generic rank and the original bounded fixed factors

Let `N=am^2`. At a full-span assignment, an `N by N` minor of the original Jacobian (1) is a nonzero polynomial in the fixed factor coordinates. Every entry has degree two, so the minor has total degree at most `2N`. The elementary product-grid lemma says that a nonzero polynomial of degree at most `2N` cannot vanish on all of `{0,...,2N}` in every coordinate. Induction on the number of variables proves the lemma from the univariate root bound.

Therefore there is one fixed integral factor assignment in that grid at which (1) is surjective. For every complex output tensor, solve its linear tangent equation using that same assignment. This is precisely the required order of quantifiers in the bounded-factor parent; it is not a claim that every output tensor has tensor rank at most `R_a(m)`.

For generic tensor rank, a full Jacobian makes the rank-`r` parametrization dominant in characteristic zero. Its constructible image contains a nonempty open. The dimension lower bound rules out a smaller generic count than `ceil(N/(a+2m-2))`. Thus the generic rank is exactly (2). Friedland's original Section 3 provides the Jacobian/generic-rank framework, and Conjecture 5.1 identifies the target ceiling in Section 5.

## 11. Sources, inherited dependencies, and remaining gap

Primary external sources:

- S. Friedland, *On the generic and typical ranks of 3-tensors*, arXiv:0805.3777v5, Sections 3 and 5, especially Conjecture 5.1: https://arxiv.org/pdf/0805.3777
- H. Abo, G. Ottaviani, C. Peterson, *Induction for secant varieties of Segre varieties*, arXiv:math/0607191v3. Its actual partial-tangent/specialization framework is relevant background; this proof does not replace its abundance hypotheses with unrestricted induction: https://arxiv.org/pdf/math/0607191
- J. S. Milne, *Algebraic Groups and Arithmetic Groups*, Theorem 21.6: https://www.jmilne.org/math/CourseNotes/aag.pdf
- J. S. Milne, *Algebraic Groups*, corrected 2022 edition, Corollary 17.3: https://www.jmilne.org/math/Books/iAG2022.pdf

The exact research-source copies and their hashes are recorded in `SOURCE_MANIFEST.json`. The old extended-core elimination, cross-head reconstruction, width-one border, odd grid and parity-anchor statements are inherited proof dependencies, not silently new results from the finite gadgets. The prior primary-literature audit is included for scope; the new source added to the mathematical chain is the precisely checked Borel fixed-point theorem. No exhaustive bibliographic or literature-priority claim is made.

What remains for the assigned parent is a uniform proof of all required anchors below `M_e(a)` as odd `a` varies without bound, or another construction covering them. The earlier `nu=1` multi-triple theorem already improves one width parity to a quadratic onset in part of that region; (3) supplies both parities at a cubic onset and does not supersede every finer previous result. General rectangular formats and geometric Lean formalization also remain open in this research project. Neither the arithmetic CI nor these paper/certificate checks constitute official acceptance of the original parent.
