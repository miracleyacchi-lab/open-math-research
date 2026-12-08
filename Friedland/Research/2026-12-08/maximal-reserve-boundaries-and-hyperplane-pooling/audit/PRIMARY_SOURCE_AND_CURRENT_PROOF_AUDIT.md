# Primary-source and current proof audit

2026-12-08 JST. Scope: selected current primary literature, the latest joint-column
proof, and its actual marked-normal dependency. This is neither a complete
bibliography nor an independent reproof of the entire research archive.

## Current repository sources actually read

Pinned repository: `miracleyacchi-lab/open-math-research`.
Read commit: `b595734ad19fa1f9a2a4811d6fc5111cd3d101fe`.

| Source | Git blob | Scope of this audit |
|---|---|---|
| `Friedland/Research/2026-12-08/joint-column-rounding/PROOF.md` | `40df6524c244f0edc7a0cbf98016dcb421a5e04a` | Read all displayed proof, including the actual-pair differential, pooling and original-rank bridge |
| `Friedland/F062_NORMAL_BATCH.md` | `6416ad8ebc75914b93b8e3a8400b2e0bbf138bc2` | Read all displayed proof, including Cauchy witnesses, odd repairs, exception, independent-column hypothesis and growth bridge |

Unchanged local copies are `JOINT_COLUMN_ROUNDING_SOURCE.md` and
`F062_NORMAL_BATCH_SOURCE.md`. The concurrent satellite, proportional-scaling
and coefficient-one entries were available in the inherited task record; their
entire proofs and full historical certificate suites were **not** independently
replayed by this audit. They must retain their existing evidence labels.

## Definition checks

In the local theorem `f_d(b,c,t,E)` denotes the conormal dimension of `t` full
Segre tangents and `E` first-factor arms in `A tensor B tensor C`, with factor
dimensions `d,b,c`. Its lower bound from the number of effective equations is

\[
[dbc-t(d+b+c-2)-dE]_+.
\]

This does not say that every tensor has a rank bounded by `t+E`. First-only arms
are partial tangent contributions; promoting an arm to a full tangent is allowed
for an upper bound, but has its own point budget. The generic rank is derived
only after an original full tangent span is established at the original critical
count, and combined with the parameter lower bound.

The annihilator and all dual evaluations are algebraic bilinear duality, with no
complex conjugation. A corank here is a target-space quotient dimension, not the
dimension of the kernel in tangent-parameter coordinates.

## Audit of the dominant free-column evaluation-plane lemma

For `n=db-t=dk+q`, `0<q<d`, `w=b-k`, the proof assumes

\[
t=dw-q,\qquad k\ge d-q,\qquad w\ge\max(2,q).
\]

These conditions have specific uses. The `q` missing diagonal cells fit inside
the `d x w` rectangle because `q<=w`; the cyclic shifted column `j(alpha)`
exists because `w>=2`; and the `d-q` independent lifted row labels fit in the
`k`-dimensional moving subspace because `k>=d-q`. No condition can be dropped
by merely counting the source dimension.

At the constructed base point, the projected marked pairs are a basis of all
coordinate cells except `(alpha,alpha)`, `alpha<=q`. Replacing the cell
`(p,j(alpha))` by `(e_p+e_alpha) tensor f_j(alpha)` retains the same projected
span: `(alpha,j(alpha))` is an undeleted cell. The different shifted columns
prevent incompatible replacements. Every projected pair remains rank one.

After lifting the replaced second factors by `u_(p-q)` and moving
`Y=graph(epsilon S)`, the complementary `q` conormal basis vectors may be
normalized by their deleted-cell values. Differentiating the actual annihilation
equations then gives out-of-plane evaluation entries

\[
S_{\alpha,p-q},\quad1\le\alpha\le q,\quad q<p\le d.
\]

These are `q(d-q)` independent chart entries, exactly the dimension of
`Gr(q,A*)`. Full differential therefore proves dominance in characteristic zero.
All normalization pivots, evaluation ranks and derivative minors are nonzero
polynomial/rational-open conditions on the common actual pairs and common
evaluation vector. They have a nonempty intersection.

For any fixed finite number of free columns, their `Y_j` are independent
variables after the common pairs and evaluation vector are fixed generically.
The product of dominant maps is dominant. The coordinate-plane configuration
used in the subsequent pooling argument need not itself be attained by a
particular special common-pair tuple. It proves that a target rank condition is
a nonempty open; dominance gives a nonempty inverse image. This avoids an
unjustified assertion that free normal planes are arbitrary coefficients.

## Audit of the pooling and its limitations

F062 relabels its factor dimensions `(a,t,p,b)` as `(b,d,t,c)` in the newer
proof. Its exceptional `(3,3,1)` therefore is exactly the stated
`(b,d,h)=(3,3,1)`. Independent marked third factors require `c>=t`; that is an
essential hypothesis of this normal-column construction.

Under `h|d`, batches of `d/h` marked labels have an injective common-vector
evaluation onto a `d`-dimensional target. A full batch is killed by one actual
probe, and a last incomplete batch has an injective image of dimension less
than `d`. Each of the `k` free-column probes gives `d` independent equations:
the complete `dk`-row system has full row rank, so every prefix does too.

Once the free residuals have dimension `q`, the product-dominance lemma and
the independently chosen scalar third-factor coefficients justify the cyclic
coordinate allocation. On a coordinate with incidence `r_i`, a `J`-row
Vandermonde probe matrix has rank `min(J,r_i)`. Balanced incidences differ by
at most one, hence their sum is `min(dJ,sum r_i)`. Finite products of the
prefix minors give one tuple satisfying all relevant prefixes.

No mathematical gap was found in these displayed steps under the stated
hypotheses. However, they do not prove the following:

- dependence-compatible marked-column elimination when `t>c`;
- unrestricted `h` in the entire multiple-probe marked theorem;
- joint injectivity of the original square mixed arms merely from each group's
  individual injectivity;
- complete assigned-parent coverage or a geometric Lean kernel proof.

The new separate file `NORMAL_BATCH_SATURATION.md` extends the one-probe
rank statement to all label-set sizes. It explicitly gives a rank-5 versus
rank-6 subspace-arrangement example showing why even optimal ranks for all
one-probe subsets are not enough for multiple probes.

## Primary literature checked and what it licenses

### Friedland: original conjecture and existing perfect families

S. Friedland, *On the generic and typical ranks of 3-tensors*, LAA 436 (2012),
478–497, DOI `10.1016/j.laa.2011.05.008`.
[Primary arXiv PDF, v5](https://arxiv.org/pdf/0805.3777).
Read §5, equations (5.1)–(5.11), Conjectures 5.1 and 5.2.

Conjecture 5.1 has sorted dimensions `3<=m1<=m2<=m3<=(m1-1)(m2-1)` and
excludes `(3,2p+1,2p+1)`. It concerns the exact generic rank, not maximum rank.
Equation (5.11) settles the critical boundary. Equation (5.9) also lists perfect
formats with two even factors when half the predicted rank is integral.
Consequently the concurrent example `(6,12,20;r=40)` is already covered by
that recorded theorem. The example `(9,15,32;r=80)` has only one even factor,
so (5.9) alone does not cover it; this is not a claim of novelty for that example.

### Abo–Ottaviani–Peterson: partial tangents are hypotheses to prove

H. Abo, G. Ottaviani, C. Peterson, *Induction for secant varieties of Segre
varieties*, Trans. AMS 361 (2009), 767–792.
[Primary arXiv PDF](https://arxiv.org/pdf/math/0607191).
Read Definition 3.2 and the worked reduction discussion around Example 3.19.

Their `T` statements include full tangents and partial factor-direction tangent
spaces; expected dimension is part of a statement to establish. It is not an
automatic property of all mixed auxiliary problems. The worked discussion
explicitly encounters a false `T(2,2,2;3;0,1,1)` specialization and changes the
reduction. This supports retaining actual local hypotheses and common-parameter
rank conditions instead of assuming arbitrary partial systems are nondefective.

### Blomenhofer–Casarotti: near-optimal is not critical equality

A. Taveira Blomenhofer, A. Casarotti, *Nondefectivity of invariant secant varieties*.
[Primary arXiv HTML, v2](https://arxiv.org/html/2312.12335v2).
Read Theorem 1.1 and the Segre–Veronese specialization, Theorem 4.8.

For an invariant irreducible affine cone of dimension `N` in an irreducible
module `L`, the theorem proves nondefectivity for
`r<=dim(L)/N-N` and bounds generic rank by `dim(L)/N+N` from above.
For the ordinary three-factor Segre cone, `N=a+b+c-2`. This leaves the critical
integer rank untouched in general; it cannot supply a missing exact final
evaluation rank.

### Abo–Brambilla–Galuppi–Oneto: degree assumptions exclude ordinary Segre

H. Abo, M. C. Brambilla, F. Galuppi, A. Oneto, *Non-defectivity of
Segre–Veronese varieties*, Proc. AMS Series B 11 (2024), 589–602.
[Primary arXiv PDF](https://arxiv.org/pdf/2406.20057).
Read Theorems 1.1 and 1.2.

The first theorem assumes every multidegree is at least three. The second allows
one factor of degree one, with all other multidegrees at least three and a rank
range restriction. Neither directly treats ordinary `(1,1,1)` Segre tensors.

### Doležálek–Ken: relevant degeneration method, different tensor space

M. Doležálek, N. Ken, *Secant varieties of Segre-Veronese varieties
P^m x P^n embedded by O(1,2) are non-defective for n >> m^3, m>=3*,
J. Symbolic Comput. 135 (2026), 102546, DOI `10.1016/j.jsc.2025.102546`.
[Primary arXiv PDF, v2](https://arxiv.org/pdf/2503.21972).
Read Theorem 1.1 and the introduction's proof outline.

The stated sufficient bound is `n>=m^3-m-3` when `m` is even and `n` odd;
otherwise it is `n>=ceil((m^3-2m-5)/2)`, with `m>=3`.
The theorem concerns `U tensor Sym^2 V`, so it is not a full-span result in
`U tensor V tensor V`. Its coordinate degeneration and finite-base-case
methodology is relevant, but transferring the conclusion would require an
additional unsymmetrized tangent argument.

### Jagiełła–Jelisiejew: current version and remaining open problem

J. Jagiełła, J. Jelisiejew, *Unrestrictions and concise secant varieties*.
[Version history](https://arxiv.org/abs/2604.24879),
[primary HTML v3](https://arxiv.org/html/2604.24879v3).
The live record has v3 dated **2026-09-19**; v2 was 2026-06-29 and v1
2026-04-27. The preceding review used v1, so the version was updated here.

Section 1.5.2 still describes the general Segre nondefectivity classification as
open. Lemma 4.22, in the subgeneric range `m<s(Seg)`, translates nondefectivity
to generic finiteness of the concise-secant morphism. This is a new geometric
framework and does not itself prove all critical ranks in the original question.

### Other primary comparisons reopened

T. Lickteig, *Typical tensorial rank*, LAA 69 (1985), 95–120,
[publisher record](https://www.sciencedirect.com/science/article/pii/0024379585900709),
DOI `10.1016/0024-3795(85)90070-9`: the displayed primary abstract states the
exact cubic format formula except dimension three. This cannot by itself
replace a proof of every unequal square format `a x m x m`.

F. Gesmundo, *An asymptotic bound for secant varieties of Segre varieties*,
[primary arXiv PDF](https://arxiv.org/pdf/1209.1732), Theorem 1.1:
a constant `Theta_k in (0,1)` gives nondefectivity below `Theta_k` times the
dimension ratio. The theorem is a subcritical bound, not critical equality.

W. Bruzda, S. Friedland, K. Życzkowski, *Rank of a tensor and quantum
entanglement*, Linear Multilinear Algebra 72 (2024), 1796–1859,
[primary arXiv v4 PDF](https://arxiv.org/pdf/1912.06854), Conjecture 4.12 and
§4.5: the conjecture is restated and numerical verification through largest
dimension 20 is described. Finite numerical evidence is not an all-dimensional
proof. Publication year and arXiv version date are different facts.

The [current Formal Conjectures declaration](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/)
retains the original generic-rank conjecture as `research open` in the retrieved
public source. This is a status check, not a mathematical dependency of a proof.

## Executed audit evidence and remaining scope

`verify_normal_batch.py` produced 220 actual normal systems and 758 exact batch
ranks over GF1009 and GF1013, plus 20 corank-one derivative controls, all passing
without retries. The script independently forms the literal equations and
evaluations; it does not load predicted normal coefficients. The original
joint-column 444 prefix ranks and older satellite suites were not replayed here.

The new one-probe result remains an auxiliary theorem. The endpoint
`h=d-1` multiple-probe development from the joint agent has a valid combined
dominance mechanism (marked images equal independently variable `x_i^perp`).
Its completed proof was subsequently reviewed in `HYPERPLANE_ENDPOINT_REVIEW.md`,
including its direct normal proof and perfect rectangular corollary. Neither auxiliary result
alone establishes the assigned square parent when marked third factors are
dependent. No original-parent closure, global-priority assertion, exhaustive
literature coverage, new formal acceptance or geometric Lean verification is
claimed.
