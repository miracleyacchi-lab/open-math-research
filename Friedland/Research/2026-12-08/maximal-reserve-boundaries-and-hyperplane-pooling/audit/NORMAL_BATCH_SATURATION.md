# Saturation of a single actual marked-normal batch

2026-12-08. Paper auxiliary lemma, not closure of the assigned square parent.

## Statement and provenance

Let `A,Z` be complex vector spaces of dimensions `a>=3,d>=2`. Let

\[
1\le h<d,\qquad p=(a-1)(d-1)+1-h.
\]

For generic actual pairs `(x_i,z_i) in A x Z`, `1<=i<=p`, define

\[
N_i=\{F\in A^*\otimes Z^*:F(x_i,-)=F(-,z_i)=0,
\ F(x_j,z_j)=0\ (1\le j\le p)\}.
\]

These are `h`-dimensional. Fix a generic common `x_0 in A`. For every subset `I` of labels,

\[
\operatorname{rank}\left(\bigoplus_{i\in I}N_i\longrightarrow Z^*,
 (F_i)\longmapsto\sum_{i\in I}F_i(x_0,-)\right)
=\min(h|I|,d),                                                    \tag{1}
\]

except `(a,d,h)=(3,3,1)`. In that exception the rank is `min(|I|,2)`.
The common tuple of actual pairs and `x_0` can satisfy (1) for all subsets simultaneously.

The case `h|I|<=d`, including its parity repairs, and the exceptional exact statement are dependencies from `Friedland/F062_NORMAL_BATCH.md`, blob
`6416ad8ebc75914b93b8e3a8400b2e0bbf138bc2`, read at commit
`b595734ad19fa1f9a2a4811d6fc5111cd3d101fe`. Its unchanged source is included as
`F062_NORMAL_BATCH_SOURCE.md`. The addition here is saturation when `h|I|>d`,
especially when `h` does not divide `d`. No assertion of literature priority is made.

## Cauchy family of actual normals

Use `d` distinguished labels with `z_j` a basis. In the first factor use three
coordinates `e_0,e_{a-2},e_{a-1}`, and let

\[
x_j=w_je_0+v_je_{a-2}+e_{a-1},\qquad
\beta(z_j)=1,\quad\alpha_k(z_j)=u_{jk}.
\]

The `v_j` are distinct and nonzero. Add `(a-3)(d-1)` marks whose first factors
are the other coordinate rows and whose second factors span `ker beta` in each
row. Add `d-h-1` marks on `e_0`, with second factors a basis of
`ker(beta,alpha_1,...,alpha_h)`. This makes exactly `p-d` background labels.

For distinguished label `i`, each normal basis element indexed by `k` has
`e_0` row `alpha_k-u_ik beta`. Its last two rows are uniquely determined by
the radial equations. Evaluation at `x_0=e_{a-1}` is the row vector

\[
D_{(i,k),j}=K_{ij}(u_{jk}-u_{ik}),\qquad
K_{ij}=\frac{v_iw_j-v_jw_i}{v_j-v_i}=K_{ji},\quad D_{(i,k),i}=0.       \tag{2}
\]

This is an actual normal-space family, not a freely specified coefficient matrix.
Independence of `beta,alpha_1,...,alpha_h` is an additional nonempty open condition.
For a nonzero minor in the parameters `u,w,v`, it may be imposed afterward:
a minor nonzero at a special choice stays nonzero on an open subset, which
intersects the independence open. Thus zero layers at an intermediate degeneration
cause no obstruction to the resulting actual witness.

## Reduction to the first saturated batch

It suffices to prove (1) for `s=ceil(d/h)` labels. Every larger set contains such
a subset. If `hs=d`, F062 already applies. Hence assume

\[
(s-1)h<d<sh.
\]

In particular `h>=2` and `2<=s<=d`. Relabel the desired batch as the first
`s` distinguished labels `I`. Distinct subset witnesses yield nonzero maximal
minors in the same irreducible actual-pair parameter space; a finite product
then gives the simultaneous statement.

## Even batch size

Suppose `s` is even. Split `I` into equal sets `G_0,G_1`, setting
`w=u_1=0` on `G_0`, `w=u_1=1` on `G_1`, and `u_k=0` there for `k>=2`.
The first-layer `s x s` matrix on `I` has zero diagonal blocks and invertible
off-diagonal scaled Cauchy blocks, hence is invertible.

Partition the other `d-s` distinguished columns into sets `J_2,...,J_h` of
sizes at most `s`; this is possible because `d<=hs`. On `J_k` set `u_k=1`,
all other `u_l=0`, and `w_j=2v_j`. Layer `k>=2` vanishes on `I` and on
`J_l` for `l!=k`. Its entries on `J_k` are

\[
\frac{v_j(2v_i-w_i)}{v_j-v_i}.
\]

Select `|J_k|` distinct rows among the `s` label rows in that layer. Each selected
square block is a scaled Cauchy matrix and is invertible when also `2v_i-w_i!=0`.
There are `s+sum |J_k|=d` selected rows. Block elimination proves their `d x d`
minor is nonzero.

## Odd batch size: a truncated corank-one repair

Suppose `s>=3` is odd. Put `|G_0|=(s-1)/2`, `|G_1|=(s+1)/2` and use the same
first-layer data on `I`. The first-layer square matrix has rank `s-1`, with a
one-dimensional right kernel `n` supported on `G_1`; all entries there are
nonzero by maximal Cauchy minors. Choose one additional distinguished column
`j_0` of `G_0` type. The `s` first-layer rows on `I union {j_0}` have rank `s`.

Partition the remaining `d-s-1` distinguished columns into `J_2,...,J_h`, with

\[
|J_2|\le s-1,\qquad |J_k|\le s\quad(k>=3).
\]

Such a partition exists since `d<=hs`. Give these columns the same data as in
the even construction. Select all `s` first-layer rows, `|J_2|+1` second-layer
rows whose label set `R_2` contains at least one `i_* in G_0`, and `|J_k|` rows
in every layer `k>=3`. These are exactly `d` selected rows.

At this specialization the square selected matrix has rank `d-1`. Its right
kernel is `n` on `I`, extended by zero. Its left kernel `lambda` is supported
on the selected second-layer rows, and is the unique dependence of their
`(|J_2|+1) x |J_2|` Cauchy block. When `J_2` is empty, this simply means
`lambda=e_{i_*}^*`.

Choose `s_0 in G_1` and perturb `u_{s_0,2}` by `epsilon`. Only second-layer
rows change. For `i in G_0`,

\[
(D'n)_i=K_{i,s_0}n_{s_0}\ne0.                                      \tag{3}
\]

To make `lambda D'n` nonzero, place the distinct nodes indexed by `J_2`
arbitrarily close to the nodes indexed by `R_2\setminus\{i_*\}`. Scaling those
columns by their nonzero node differences makes them tend to the corresponding
coordinate columns. Consequently the projective limit of `lambda` is the
`i_*` coordinate covector. By (3), the limiting product is nonzero. Distinct
nearby choices therefore give `lambda D'n!=0`.

For a square matrix of rank `d-1`, a nonzero product of left kernel, derivative,
and right kernel is equivalent to a nonzero first coefficient of its determinant:
choose invertible bases taking the base matrix to `diag(I_{d-1},0)` and expand.
Hence the selected determinant is a nonzero rational function of `epsilon`.
Some nonzero parameter yields full rank `d`. Intersect with the independence
open for `beta,alpha_1,...,alpha_h` and the distinct-node opens to obtain the
actual normal-space witness. This proves saturation in all the remaining cases.

## What this does not prove

Equation (1) concerns **one** common-point evaluation of any chosen batch.
It does not remove the `h|d` assumption from the entire multiple-probe theorem,
nor prove the mixed-arm square parent. A single overfull batch retains
`hs-d` coupled degrees of freedom; they cannot be treated as new independent
normal columns without another argument.

A sharp elementary warning: in `W=C^3`, let

\[
S_1=\langle e_1,e_2\rangle,\quad
S_2=\langle e_1,e_3\rangle,\quad
S_3=\langle e_1,e_2+e_3\rangle.
\]

Every subcollection has sum dimension `min(2|I|,3)`. Nevertheless, for three
general vectors `v_i in C^2`, the map

\[
\bigoplus_{i=1}^3 S_i\longrightarrow W\otimes C^2,
 (s_i)\longmapsto\sum_i s_i\otimes v_i
\]

has rank `5`, not `6`. Any relation `sum c_i v_i=0` gives the nonzero kernel
tuple `(c_i e_1)`. Modulo the common line, the three remaining directions are
independent, so the rank is exactly `5`. Thus even maximal rank of every
one-probe subset does not provide all the intersection information needed for
joint probes. This is a linear-algebra counterexample to an inference, not
a tensor-variety counterexample.

## Executed exact controls

`verify_normal_batch.py` independently forms the literal constraints
`F(x_i,-)=0`, `F(-,z_i)=0`, `F(x_j,z_j)=0` over GF1009 and GF1013.
All `a in {3,4}`, `2<=d<=11`, `1<=h<d` were checked: 220 actual systems,
758 selected-batch ranks, including the exceptional case. Twenty odd truncated
Cauchy fixtures additionally verify base rank `d-1`, nonzero kernel-derivative
product, and a full-rank perturbation. No retries occurred. These finite checks
do not replace the preceding symbolic proof. Full deterministic seeds and
results are in `NORMAL_BATCH_CHECKS.json`.
