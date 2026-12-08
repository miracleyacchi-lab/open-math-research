# Dependent marked columns: exact relation elimination and a uniform odd-width receiver

2026-12-08. Work over `C`. The square critical parent remains open.
This note gives an actual dependent-column construction, not only a
reformulation of a scalar determinant. No numerical examples are used
in its proof. The main statement is a uniform local receiver theorem:

\[
\boxed{\begin{gathered}
m=2s+3,\quad s\ge0,\quad t=3s+3=3(m-1)/2,\\
f_3(m,m,t,E)=[3(s+2)-3E]_+\qquad(E\ge0).
\end{gathered}}\tag{A}
\]

Here `f_3` is the generic conormal dimension of `t` actual full tangent
spaces in `A⊗B⊗C`, `dim A=3`, `dim B=dim C=m`, together with `E`
actual first-only arms `A⊗u_e⊗v_e`. For `s≥1`, the marked third-factor
list is necessarily dependent: `t>m`. All three original tangent arms
are retained.

## 1. Exact elimination using the common relation space

First allow `dim A=d`, `dim B=b`, `dim C=c`, and `t≥c` actual own
points `(x_i,y_i,z_i)`. Assume the pair products `p_i=x_i⊗y_i` are
independent and the third-factor matrix

\[
Z:\mathbb C^t\longrightarrow C,\qquad e_i\longmapsto z_i
\]

has rank `c`. Put

\[
P=\langle p_1,\ldots,p_t\rangle,\quad L=P^\perp,
\quad R=\ker Z,\quad\dim R=t-c,
\]

and define the actual marked normals

\[
N_i=\bigl(P+A\otimes y_i+x_i\otimes B\bigr)^\perp\subset L.
\tag{1}
\]

A tensor conormal can be viewed as a map `F:C→A*⊗B*`. The own
third arms require `F(C)⊂L`; the two other own arms require
`F(z_i)∈N_i`. Evaluation at the `z_i` therefore identifies the exact
own conormal with

\[
\mathcal K_Z\cong\ker\left[
\bigoplus_{i=1}^t N_i\xrightarrow{\Delta_R}\operatorname{Hom}(R,L)
\right],
\quad
\Delta_R((G_i)):\lambda\longmapsto\sum_i\lambda_iG_i.
\tag{2}
\]

Indeed, a tuple in `L^t=Hom(C^t,L)` descends uniquely through the
surjection `Z` exactly when it vanishes on `R`. This proves both
directions of (2), with no rank assumption on `Δ_R`.

An external actual first arm at `(y,z)` adds the condition

\[
\mathcal E_{y,z}((G_i))=
\sum_i\beta_i\operatorname{ev}_y(G_i)=0\quad\text{in }A^*,
\qquad Z\beta=z.\tag{3}
\]

This is independent of the chosen lift `β`, by (2). Thus the external
maps remain actual rank-one evaluations, not freely chosen linear
functionals on the relation kernel.

For generic pairs, when `t−1≤(d−1)(b−1)`,

\[
\dim L=db-t,
\quad\dim N_i=db-t-d-b+2.\tag{4}
\]

For the second formula, project the other `t−1` pair products into
`(A/Cx_i)⊗(B/Cy_i)`. They generically have rank `t−1`, since actual
rank-one products span that quotient and independent coordinate products
give a minor witness. All finitely many dimension opens coexist.

## 2. A three-normal spanning theorem with actual common pairs

**Theorem 1.** Let `dim A=3`, `dim B=b`, `t=b+s`, and

\[
s\ge0,\qquad b\ge2s+3.
\tag{5}
\]

For generic actual pairs, set

\[
n=\dim L=2b-s,\qquad h=\dim N_i=b-s-1.
\]

Then **every three distinct** marked normals span `L`:

\[
N_i+N_j+N_k=L.\tag{6}
\]

At `b=2s+3` this sum is direct, because `3h=n`.

### Explicit witness for one designated triple

Take that triple to be labels `1,2,3`. Choose bases `e_1,e_2,e_3`
of `A` and `f_1,…,f_b` of `B`. The first `b` pairs have
`y_j=f_j`; take `x_i=e_i` for `i=1,2,3`. For each `1≤l≤s`, reserve
two distinct indices `j_l,k_l>3`, disjoint across `l`, and set

\[
x_{j_l}=(1,2,3),\qquad x_{k_l}=(2,3,1).
\]

Any remaining base `x_j` can be `(1,2,3)`. Let `e=(1,1,1)` and
choose the extra pair of label `b+l` to be

\[
(x_{b+l},y_{b+l})=(e,f_{j_l}+f_{k_l}).\tag{7}
\]

The first `b` pairs have annihilator

\[
L_0=\bigoplus_{j=1}^b x_j^\perp,
\qquad\dim L_0=2b.
\]

The extra pair equations on `G=(G_j)∈L_0` are

\[
\lambda_l(G)=e\cdot(G_{j_l}+G_{k_l})=0.
\tag{8}
\]

They are independent, because their supports are disjoint and each
is nonzero. Hence the full pair span has dimension `b+s` and
`L=ker(λ_1,…,λ_s)⊂L_0` has dimension `n=2b−s`.

Before imposing (8), the normal at anchor `i=1,2,3` is

\[
N_i^0=\{G\in L_0:G_i=0,\ G_j\in
\mathbf C(e_i\mathbin{\times}x_j)\ (j\ne i)\}.
\tag{9}
\]

It has dimension `b−1`. Each `λ_l` restricts nontrivially to each
`N_i^0`; explicitly the coefficients `e·(e_i×x_j)` at the two
reserved columns are respectively

\[
(-1,2,-1)\quad\text{and}\quad(2,-1,-1),
\]

indexed by `i=1,2,3`. Their disjoint supports prove that all `s`
restrictions are independent. Therefore
`N_i=N_i^0∩L` has the required dimension `h=b−s−1` for each anchor.

### Proving their sum is all of L

Let `g∈L_0*` annihilate `N_1+N_2+N_3`. Since the restrictions of
the `λ_l` to each `N_i^0` are independent, there are coefficients
`a_{il}` such that

\[
g|_{N_i^0}=\sum_l a_{il}\lambda_l|_{N_i^0}.
\tag{10}
\]

At any nonanchor column `j`, the three cross products satisfy

\[
\sum_{i=1}^3(x_j)_i(e_i\times x_j)=0.
\]

Applying (10) to the two columns for `l` gives

\[
\begin{pmatrix}-1&4&-3\\4&-3&-1\end{pmatrix}
\begin{pmatrix}a_{1l}\\a_{2l}\\a_{3l}\end{pmatrix}=0.
\tag{11}
\]

The two rows are independent (the first two columns have determinant
`−13`), and their kernel is `C(1,1,1)`. Thus `a_{1l}=a_{2l}=a_{3l}`
for every `l`. Subtract the resulting common linear combination of
`λ_l` from `g`. The remainder annihilates all three `N_i^0`.

But `N_1^0+N_2^0+N_3^0=L_0`: at a nonanchor column the cross products
`e_i×x_j` span `x_j^perp`; at anchor column `j`, the two available
cross products with `i≠j` span `e_j^perp`. Hence that remainder is
zero. We have proved that the annihilator of `N_1+N_2+N_3` in `L_0*`
is exactly `span(λ_l)`, proving (6).

### Generic and simultaneous quantifiers

The explicit witness has both the required pair rank and the required
three normal dimensions. On these constant-rank opens, kernel bases
can be chosen on rational pivot charts; the full span condition (6)
is a nonzero minor condition. It therefore holds generically in the
irreducible space of actual pairs. Relabeling proves a nonempty open
for each designated triple. Their finite intersection, together with
all individual dimension opens (4), is nonempty. This proves Theorem 1
for one common actual tuple. No abstract generic `N_i` have been used.

## 3. Exact dependent-column packet decomposition

Keep (5), and now set `dim C=b`. Divide `3s` labels into `s`
disjoint triples, leaving `b−2s` singleton labels. Give each triple
a separate two-dimensional summand of `C` and prescribe its `z`
vectors as

\[
z_{i_l}=c_l,\qquad z_{j_l}=d_l,\qquad z_{k_l}=c_l+d_l.
\tag{12}
\]

Give each singleton its own independent coordinate of `C`. This is
an actual full-rank `b×(b+s)` third-factor matrix. Its `s` independent
relations have disjoint three-label supports.

Equation (2) now gives a literal direct-sum decomposition of the own
conormal:

\[
\mathcal K_Z\cong
\bigoplus_{l=1}^s
\ker\left(N_{i_l}\oplus N_{j_l}\oplus N_{k_l}
 \xrightarrow{(G_i,G_j,G_k)\mapsto G_i+G_j-G_k} L\right)
\ \oplus\!\bigoplus_{\text{singletons }i}N_i.
\tag{13}
\]

Theorem 1 makes each displayed packet map onto. Its kernel dimension
is

\[
\rho=3h-n=b-2s-3\ge0.
\tag{14}
\]

Thus the exact conormal dimension at this specialization is

\[
s\rho+(b-2s)h
=b^2-b-(2b+1)s
=3b^2-(b+s)(2b+1).\tag{15}
\]

The last expression is the universal dimension-count lower bound for
the own conormal. Consequently it is also its generic dimension.
This is an actual maximal-rank dependent-column construction for every
pair `(b,s)` in (5).

At the extreme `b=2s+3`, each packet kernel is zero and there are
exactly three singletons. The conormal therefore vanishes on all the
two-dimensional packet summands of `C` and is supported on the final
three-dimensional summand `C_0`. This stronger support conclusion,
not only its dimension, is used below.

When `b>2s+3`, the packet kernels in (13) have the positive dimension
`rho`. They have **not** disappeared. Any further interpolation theorem
must treat their actual evaluations (3), coupled with the singleton
normals. Theorem 1 alone cannot remove them.

## 4. An explicit 3×(2s+3)×3 mixed-arm lemma

**Lemma 2.** Let `dim A=dim C_0=3` and `dim B=2s+3`. Three actual
full tangents, `3s` additional actual third-only arms
`x_j⊗y_j⊗C_0`, and `s+2` actual first-only arms span `A⊗B⊗C_0`
for a nonempty open set of their actual factors. The three own third
vectors may be fixed to an ordered basis of `C_0`.

**Base block.** Split

\[
B=B_0\oplus B_1\oplus\cdots\oplus B_s,
\quad\dim B_0=3,\quad\dim B_l=2\ (l\ge1).
\]

Choose the three full marks to be coordinate triples in
`A⊗B_0⊗C_0`. On `B_0`, their conormal has one scalar at every
off-diagonal `(B,C_0)` cell, in the unique remaining `A*` coordinate;
there are six such scalars. Two first-only probes suffice: take
their `B_0` vector to be `(1,1,1)` and their `C_0` vectors to be
`(1,1,1)` and `(1,2,3)`. In each `A*` coordinate the two scalars
of the corresponding unordered off-diagonal pair receive a 2×2
matrix with distinct second-row coefficients. Its determinant is
nonzero, so both scalars vanish.

**One two-dimensional growth block.** Use a basis `(g_0,g_1)` of
`B_l`. A dual tensor on this block is a pair of 3×3 matrices
`(M_0,M_1)`, with rows indexed by `A` and columns by `C_0`. The
second arms of the same three full marks require both matrices to
have zero diagonal.

Let

\[
T=\begin{pmatrix}0&1&0\\0&0&1\\1&0&0\end{pmatrix}.
\]

For each of the three cube roots of unity `mu`, put

\[
x_\mu=(1,\mu^2,\mu),\qquad y_\mu=\mu g_0+g_1.
\tag{16}
\]

Then `x_mu^T T=mu x_mu^T`, and the three `x_mu` are independent.
The three third-only arms at these pairs impose

\[
x_\mu^T(\mu M_0+M_1)=0\quad\text{for all }\mu,
\]

so `M_1=−T M_0`. One further first-only probe, at
`(g_0,(1,1,1))`, imposes `M_0(1,1,1)^T=0`. A zero-diagonal
matrix with this row-sum condition has the form

\[
M_0=\begin{pmatrix}0&a&-a\\b&0&-b\\c&-c&0\end{pmatrix}.
\]

The zero diagonal of `M_1=−TM_0` gives respectively `b=0`, `c=0`,
and `a=0`. Thus this entire two-dimensional block vanishes.

All added arms are supported in their specified `B` summands. The
three full marks supply their second-arm directions in every summand;
those directions are genuine original tangent columns. The base block
and the `s` growth blocks together use exactly `3s` additional third
arms and `s+2` first arms, and kill the complete conormal. Every datum
used is an actual factor. The resulting nonzero maximal minor proves
the claimed nonempty open. ∎

This lemma is proved directly; no assumption that unrelated two-arm
systems with independently chosen factors remain valid after identifying
their factors has been made.

## 5. Proof of the main receiver theorem

Let `m=2s+3`, `t=3s+3`. Use the third-factor packet pattern (12),
with the three singleton labels `1,2,3` supported on a fixed basis
of `C_0`. Theorem 1 and Section 3 give a nonempty open in the actual
pair variables `(x_i,y_i)_{i=1}^t` on which the own conormal is
supported entirely on `C_0`.

For a conormal supported on `C_0`, the three singleton labels impose
their ordinary full tangent conditions. Each of the other `3s`
labels has `z_i` in a packet summand, so its first and second arms
impose no further condition on this supported tensor; its third arm
still imposes the actual condition `F(x_i,y_i,-)=0` on `C_0`.
These are precisely the `3s` third-only arms of Lemma 2.

Take `s+2` external first-only probes with their third factors in
`C_0`. Lemma 2 supplies a nonempty full-rank open in the **same**
space of actual pair variables, augmented by these probe variables.
The pullback of the packet-open conditions and this full-rank open
are nonempty opens on one irreducible parameter space. They therefore
intersect. This point has simultaneously the actual packet elimination
and the actual residual interpolation. Its full original conormal
is zero.

No requirement is made that the special witnesses for these two opens
coincide. Each witnesses a polynomial minor nonzero on the same
unrestricted pair space; their nonzero product gives the common point.
The `z` packet pattern and singleton basis stay fixed throughout.

The own conormal at that common point has dimension

\[
3h=3(s+2)=3m^2-t(2m+1),
\]

by (13). Each external first-only arm contributes at most three
equations, and the `s+2` probes remove exactly all `3(s+2)` dimensions.
Their restrictions therefore form a basis of the dual conormal in
three-row blocks. Every prefix of `E≤s+2` probes removes exactly
`3E` dimensions; padding handles `E>s+2`. Combining these actual
witnesses with the universal dimension-count lower bound proves (A)
for every integer `E≥0`, with generic actual factors.

## 6. Original-square consequence and remaining interface

The theorem gives a new admissible **plain three-slice receiver** for
every odd `m`, without a `3|m` restriction. At a global total point
count `r`, this receiver sees `E=r−3(m−1)/2` outside first arms,
and is saturated when

\[
r\ge2m-1.\tag{17}
\]

For example, a fully sufficient conditional allocation is obtained
by splitting the first factor into `G` triples and `D` pairs,
`a=3G+2D`. Let `H=m^2−r`, `nu=ceil(H/(m−1))`, and assume
`2≤nu≤m`. The generic distinct-slope pair lemma gives saturation
of a pair with `nu` own labels, since `(m−1)nu≥H`. Hence

\[
r\ge2m-1,\qquad
G\frac{3(m-1)}2+D\nu\le r\tag{18}
\]

are sufficient for the original full tangent, using this triple theorem
and the retained pair theorem. Any leftover labels can be taken with
zero first factor and freely chosen long factors, contributing their
actual first arms; full rank persists after a generic perturbation.
The local minors coexist on the common global factor space. At the
critical `r`, the parameter lower bound then gives the expected generic
rank. No assertion is made that (18) holds for all original odd formats
or that the formats it covers are new to the literature.

The main gain is the proved dependent-column composition itself, with
an actual kernel splitting. For general `b>2s+3`, the positive packet
summands of dimension `b−2s−3` in (13) remain. Optimal interpolation
on those summands, or a construction at higher marked density, needs
a further proof using the actual evaluations (3). The present result
does not identify them with freely variable normal planes or invoke
cut feasibility as a replacement.

## 7. Historical dependencies and verification scope

The marked-normal definition and independent-column composition are
in `shared-normal-chart/PROOF.md` and the frozen `DENSE_NORMAL_PLANE.md`
read in this session. Their `t≤c` premise is not assumed in (2) or in
the main theorem. The preceding full-normal-band proof motivated the
question but is not needed as a black box in the new constructions.

The earlier `exact-triple-tile-rectangular/PROOF.md` proves optimal
three-slice interpolation for `t≤b`, and a different independent-column
overmarked range with `t≤c`; it explicitly leaves `t>c` open. The
intermediate triple construction in
`compressed-surplus-and-intermediate-triples/PROOF.md`, §8, has
`t=3s`, `b≥2s`, `c≥t`. That independent-column condition fails for
the present main family once `s≥1` (with its corresponding mark count).
No claim of worldwide literature priority is made.

F060 and F061 already give other dependent-column growth mechanisms
using two-arm systems. They were read and are not recounted as new.
The cyclic two-dimensional block in Lemma 2 is supplied explicitly
here with its fixed three diagonal constraints, so its factor matching
can be independently checked.

The latest graph-tag/collision-packet theorem is a separate route and
has not been silently composed with these normals. Source hashes are
recorded in `SOURCE_MANIFEST.json`. This note reports a symbolic proof
only: no new numerical rank search, official submission, or geometric
Lean verification.
