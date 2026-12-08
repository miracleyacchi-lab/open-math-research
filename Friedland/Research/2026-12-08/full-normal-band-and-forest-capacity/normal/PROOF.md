# Removing the arithmetic restriction in the actual normal-chart theorem

2026-12-08. Paper proof by the continuation reviewer. This note proves the
full range `w ≤ q ≤ w(w−1)` for arbitrary positive `p,k`, using the same
actual differential and one fixed shared list of normal forms. No finite
experiment is used in the proof. The original Friedland square parent
is not concluded by this projected-normal statement.

## 1. Statement and inherited actual chart

Work over `C`. Let

\[
p,k\ge1,\qquad w\ge2,\qquad w\le q\le w(w-1),
\quad d=p+q,\quad\dim A=d,\quad\dim B=k+w,
\quad t=dw-q.
\]

For generic fixed ordered rank-one pairs `(x_i,y_i)_{i=1}^t`, put
`P=span(x_i⊗y_i)`. For generic fixed `y_*∈B`, let `I` be the image
dimension of

\[
\Psi:\operatorname{Gr}(k,B)\dashrightarrow\operatorname{Gr}(q,A^*),
\qquad
Y\longmapsto\operatorname{ev}_{y_*}((P+A\otimes Y)^\perp),
\]

on its open domain of residual dimension and evaluation rank `q`.

**Theorem.** In this entire range,

\[
\boxed{I=\min(kw,pq).}\tag{1}
\]

The actual chart is the one in
`/workspace/scratch/811277683bbe/normal_chart_agent/PROOF.md`, Sections 2,
6, 8, and 11, SHA256
`a91ceb758f2faa782736148dac3189eafb0d224014526521538171a7a9d1a889`.
For clarity, the exact part needed here is recalled. At `B=Y_0⊕W`,
choose `f_1,…,f_w` in `W` and `y_*=Σf_i`. For shared forms
`ell_α∈W*` with nonzero coordinates and `ell_α(y_*)≠0`, and independent
forms `m_{αj}` with `m_{αj}(y_*)=0`, put

\[
F_\alpha=e_\alpha^*\otimes\ell_\alpha-
 \sum_jg_j^*\otimes m_{\alpha j},\qquad
X_{ji}=g_j+\sum_\alpha
 \frac{m_{\alpha j}(f_i)}{\ell_\alpha(f_i)}e_\alpha.
\]

The actual products `e_α⊗n_{αs}`, for a basis of `ker ell_α`, and
`X_{ji}⊗f_i` form a basis of the common annihilator of the `F_α`.
Lift the latter products to `X_{ji}⊗(f_i+a_{ji})`, with `a_{ji}∈Y_0`.
Keeping the former products unlifted, the literal derivative is

\[
D_{\alpha j}=
\ell_\alpha\otimes\sum_i n_i a_{ji}
 -(\ell_{\alpha i}n_i)_i\otimes\sum_i a_{ji},
\qquad
m_{\alpha j,i}=\ell_{\alpha i}n_i,\quad\ell_\alpha(n)=0.
\tag{2}
\]

Consequently, if `U_j⊂Y_0` has dimension at most `w−1`, choose spanning
`a_{j1},…,a_{jw}` with sum zero. The map `A_j:C^w→U_j` sending the
standard basis to these vectors satisfies `A_j 1=0`. Its restriction
to `ker ell_α` is onto: for `A_j n_0=v`, replace `n_0` by

\[
n=n_0-\frac{\ell_\alpha(n_0)}{\ell_\alpha(\mathbf1)}\mathbf1.
\tag{3}
\]

Thus every simultaneous prescription

\[
\boxed{D_{\alpha j}=\ell_\alpha\otimes v_{\alpha j},\quad
v_{\alpha j}\in U_j,\quad\dim U_j\le w-1}
\tag{4}
\]

is realized by these actual common products. The `m_{αj}` are free
independently for each `(α,j)`; the `ell_α` stay shared.

We fix throughout distinct positive rational `s_α` and

\[
\ell_\alpha=(1,s_\alpha,\ldots,s_\alpha^{w-1}).\tag{5}
\]

Every subset of at most `w` of these forms is independent; all chart
coordinate and sum conditions hold. Write `V=W*`, so `dim V=w`.

## 2. A fixed-first-factor Grassmann dominance lemma

**Lemma 1 (sharp).** Let `dim V=w`, `dim E=u`, `1≤q≤wu`, and
`c=wu−q`.
Fix `q` vectors `ell_1,…,ell_q∈V` such that every at most `w` of
them are independent. Then

\[
\Phi:E^q\dashrightarrow\operatorname{Gr}(q,V\otimes E),
\qquad(v_\alpha)_\alpha\longmapsto
S=\langle\ell_\alpha\otimes v_\alpha\rangle_\alpha
\tag{6}
\]

is dominant **if and only if `c<u`**. In that range, every nonempty open
condition on a `q`-plane can be met using these **fixed** first factors.

**Proof.** The rank-`q` domain is nonempty: distribute the `q` labels
among `u` coordinate slots of size at most `w` and use the corresponding
coordinate vectors of `E`. On this domain every `v_α` is nonzero.
Independent rescaling of the `q` vectors preserves `S` and supplies
a `q`-dimensional torus orbit in each fiber. Therefore

\[
\dim\overline{\operatorname{im}\Phi}\le q(u-1).
\]

If `c≥u`, this is strictly smaller than the Grassmann dimension `qc`,
so dominance is impossible. This proves necessity.

For sufficiency assume `0≤c<u`. The case `c=0` follows by partitioning the labels into `u`
groups of size `w` and setting `v_α` equal to the corresponding coordinate
vector of `E`. Their products form a basis of `V⊗E`; the target
Grassmannian is a point. The following argument also includes that case.

Fix one label `β`. Partition all labels into `c` groups of size `w−1`
and `u−c` groups of size `w`. Because `u−c≥1`, arrange that `β`
belongs to a group of size `w`. Assign one coordinate vector `e_h∈E`
to each group, and put `v_α=e_h` in that group. The `q` products are
independent: each coordinate summand `V⊗e_h` contains either `w−1`
or `w` independent `ell` vectors. Hence `dim S=q`.

The quotient `(V⊗E)/S` is a direct sum of one-dimensional spaces, one
for each of the `c` deficient groups. The vector `ell_β` does not lie
in the span of any deficient group's `w−1` forms: adding its distinct
label gives `w` independent forms. Consequently

\[
\ell_\beta\otimes E\longrightarrow (V\otimes E)/S
\quad\hbox{is onto}.\tag{7}
\]

Both `dim S=q` and (7) are open rank conditions on the single irreducible
parameter space `E^q`. For each label `β` the preceding coordinate
specialization proves that the respective open set is nonempty. Their
finite intersection is therefore nonempty. Choose `(v_α)` in that
intersection. Now (7) holds **for every label at once**, with the
same `S` and the same fixed list of `ell` vectors.

At such a point the differential of (6), identified with a map to
`Hom(S,(V⊗E)/S)`, sends an independent variation `dot v_α` to

\[
\ell_\alpha\otimes v_\alpha\longmapsto
\ell_\alpha\otimes\dot v_\alpha\pmod S.\tag{8}
\]

The input variations for distinct labels are independent. Because the
displayed products form a basis of `S`, and because each map (7) is
onto, (8) is onto the entire Grassmann tangent space. Over `C`, a map
with a surjective differential has dense image. Thus (6) is dominant.
This proves the lemma. ∎

The argument does not assume that every hyperplane or every `q`-plane
is obtainable. Bad special planes are allowed. It proves exactly the
generic attainability needed to intersect the next nonempty open set.
The criterion is sharp: the direction of each product varies in
dimension `u−1`, and the Grassmann tangent requirement per product is
`c`. In the lower range where `c≥u`, the old direct row construction
is used instead of asserting Grassmann dominance.

## 3. Maximal rank after one common quotient

The following elementary lemma supplies the requisite open condition;
it avoids needing a separate subspace-selection theorem.

**Lemma 2.** Let `dim V=w`, let `E=E_1⊕⋯⊕E_p` with `dim E_j=u`,
and let `0≤c≤u`, `q=wu−c`. For every `k≥1` there are a map `L:E→Y`,
`dim Y=k`, and `q`-planes `S_j⊂V⊗E_j` such that

\[
\dim(1_V\otimes L)(S_1\oplus\cdots\oplus S_p)
=\min(pq,wk).\tag{9}
\]

For one fixed such `L`, (9) is a nonempty open condition on the product
of these Grassmannians.

**Proof.** If `k≥pu`, take `L` injective. The images of the summands
are disjoint and have total dimension `pq`, which proves the claim.

Suppose `k<pu` and set `d=pu−k>0`. Choose a `d`-dimensional space `D*`
and a surjection

\[
R:E^*\longrightarrow D^*
\]

such that the images `rho_{jh}=R(e_{jh}*)` of the `pu` coordinate
vectors are full spark: every at most `d` are independent. For example,
use distinct positive rational Vandermonde columns in dimension `d`.
The dual injection identifies `D` with a subspace of `E`. Let
`Y=E/D`, `L:E→Y` be the quotient, and write
`z_0*,…,z_{w−1}*` for a basis of `V*`.

We specify `c` independent equations `F_{jh}` on each `V⊗E_j`, using
distinct local coordinate indices `0≤h<c≤u`. Put

\[
M=\min(pc,wd).
\]

List the `pc` equation positions in root-major order `b=jc+h`, with
`0≤j<p`, `0≤h<c`. For the first `M` positions define

\[
F_{jh}=z_{\lfloor b/d\rfloor}^*\otimes e_{jh}^*.
\tag{10}
\]

The index is at most `w−1`. For every remaining position set
`F_{jh}=z_0*⊗e_{jh}*`. Within each root these `c` equations are
independent because their `E_j*` coordinate indices are distinct.
Let `S_j` be their common kernel, so `dim S_j=wu−c=q`.

On `V⊗D` the selected equations become

\[
z_{\lfloor b/d\rfloor}^*\otimes\rho_{jh}.\tag{11}
\]

For each fixed `V*` coordinate there are at most `d` of these, with
distinct global indices `(j,h)`, so the full-spark property makes them
independent. Different coordinates lie in disjoint direct summands.
Thus all `M` are independent. The full restriction map of the `pc`
equations to the `wd`-dimensional space `V⊗D` has rank exactly `M`.

Writing `S=⊕S_j`, it follows that

\[
\begin{aligned}
\dim\bigl(S\cap(V\otimes D)\bigr)&=wd-M,\\
\dim(1_V\otimes L)(S)&=pq-wd+\min(pc,wd)
=\min(pq,wk).
\end{aligned}\tag{12}
\]

Here the last equality uses `q=wu−c` and `d=pu−k`.
The rank condition (9), for this fixed quotient `L`, is open, and
the construction proves it is nonempty. The case `c=0` simply has no
equations and the same dimension calculation applies. ∎

This is a statement about auxiliary subspaces in fixed vector spaces.
Lemma 1 is what permits these auxiliary subspaces to be replaced by
actual product rows with one prescribed shared first-factor list.
Without that lemma the replacement would be unjustified.

## 4. Applying both lemmas to the missing upper strip

Set `u=w−1`. Consider

\[
wu-u+1\le q\le wu,
\quad\text{equivalently}\quad
0\le c=wu-q\le u-1.\tag{13}
\]

Use the fixed shared list (5). By Lemma 1, independently for each root,
the map from its vectors `(v_{αj})_α∈E_j^q` to `S_j` is dominant.
Their product map is dominant with the **same fixed** `ell_α` in all
factors. Lemma 2 supplies one fixed `L:E→Y_0` and a nonempty open
condition on the product of Grassmannians. Its inverse image under
this dominant product map is nonempty. Therefore the actual rows

\[
\ell_\alpha\otimes L(v_{\alpha j})
\in V\otimes Y_0\tag{14}
\]

have rank `min(pq,wk)` simultaneously. They lie in `V⊗U_j` for
`U_j=L(E_j)`, and `dim U_j≤u=w−1`; there is no requirement that the
`U_j` be disjoint or that `L|E_j` be injective.

Formulae (2)–(4) now realize all rows (14) by the actual lifted product
basis. In particular this construction works for all positive `p,k`,
including `k<u` and `k>pu`; no balance or divisibility hypothesis is
needed.

The inherited product-basis and evaluation-rank conditions hold for
every allowed choice of the `m_{αj}`. The selected maximal differential
minor is nonzero at the constructed configuration. After clearing
the chart denominators, this is a nonzero polynomial in the actual
pair factors, `y_*`, and the Grassmann chart variable. At least one of
its coefficients in that chart variable is a nonzero polynomial in
the pair factors and `y_*`. Consequently the minor remains nonzero
for **generic fixed** actual pairs and `y_*`, at general `Y`.
In characteristic zero the image dimension equals the generic
differential rank, proving (1) in (13).

## 5. Completing the range and the first missing case

The earlier Section 11 proves (1) whenever

\[
q-\gcd(q,w)\le w(w-2).
\]

Since `gcd(q,w)≥1`, this already includes the entire lower strip

\[
w\le q\le w(w-2)+1=wu-u.\tag{15}
\]

The new strip (13) begins at the next integer. Their union is exactly
`w≤q≤w(w−1)`, proving Theorem (1). For `w=2` the lower strip is empty
and the upper strip gives its sole case `q=2` directly.

For the motivating case `w=3,q=5`, one has `u=2,c=1`. Lemma 1 says
that five rows `ell_α⊗v_α` with the five **fixed** full-spark `ell_α`
give a dominant family of hyperplanes in `C^3⊗C^2`. With `p=3,k=5`,
the common quotient has a one-dimensional kernel `D`; the three
hyperplane equations restrict independently on `C^3⊗D`. Thus all
15 projected actual rows are independent. The argument proves every
`p,k` in this `w=3,q=5` case, and the same upper-strip reasoning gives
the new general cases such as `w=4,q=11` and `w=5,q=17,18,19`.

## 6. Scope and review boundary

The new ingredient is fixed-shared-first-factor dominance, not merely
the statement that generic planes are spanned by some rank-one points.
The proof explicitly rules in the common `ell_α` quantifier that the
actual chart requires. All subsequent generic choices are pulled back
through that proved dominant map before being realized by (2).

This note supplies a symbolic proof; it does not report new numerical
tests, a Lean formalization, an official submission, or a solution of
the original Friedland conjecture. The `q>w(w−1)` regime is not
covered by this note. The same projected-normal map may admit other
actual lift families there, which would require a further argument.
