# Six actual detectors suffice for optimal three-row stacking

2026-12-07 JST. This note proves an algebraic reduction, not the six detector certificates themselves. It concerns actual shared mixed factors and the unrestricted pure first-basis family. The conclusion is conditional on six explicitly stated actual augmented-matrix tests. It does not infer independence of three rows from their total family span.

## 1. Setup and statement

Work over the complex numbers. Let `A,B,C` have dimensions `a,h,h`. Fix subspaces

\[
A_0\subset A,\quad B_0\subset B,\quad C_0\subset C
\]

each of codimension three. Choose complements `U_A,U_B,U_C`, each of dimension three, and bases

\[
\alpha_1,\alpha_2,\alpha_3\in\operatorname{Ann}(A_0),\quad
\beta_1,\beta_2,\beta_3\in\operatorname{Ann}(B_0),\quad
\chi_1,\chi_2,\chi_3\in\operatorname{Ann}(C_0).
\]

Let `P=((x_l,y_l,z_l))_(l=1)^k` be shared actual mixed core points, with

\[
x_l\in A_0,\qquad y_l\in B_0,\qquad z_l\in C_0.
\tag{1}
\]

Let `K(P)` be the core conormal annihilating all three tangent arms of these marks. Every tensor in

\[
W=\operatorname{Ann}(A_0)\otimes
\operatorname{Ann}(B_0)\otimes
\operatorname{Ann}(C_0)
\tag{2}
\]

belongs to `K(P)`, for every choice of marks (1).

For one width-two head block, let `p` denote its actual pure factors, with arbitrary pure first basis. On the intrinsic open where the homogeneous strip map is injective, write

\[
\mathcal S_p:K(P)\longrightarrow Q_p,
\qquad \dim Q_p=3
\tag{3}
\]

for the actual Schur map. Its target may be treated as a quotient, so no fixed row chart is required. Assume this open is nonempty.

Write `ijk=alpha_i tensor beta_j tensor chi_k`. Define six three-dimensional subspaces of `W`:

| Label | Basis |
|---|---|
| AA | `111,211,311` |
| BB | `111,121,131` |
| CC | `111,112,113` |
| AB | `111,211,121` |
| AC | `111,211,112` |
| BC | `111,121,112` |

**Theorem A (fixed-mark six-plane criterion).** Suppose that, for each of these six subspaces, some actual admissible head block makes (3) have rank three on that subspace. The block may differ between the six tests, but the mixed points `P` are fixed. Then, for every subspace `S` of `K(P)`, some actual admissible block has

\[
\operatorname{rank}(\mathcal S_p|_S)=\min(3,\dim S).
\tag{4}
\]

Consequently, for every integer `q>=0`, a generic stack of `q` independent actual head blocks, all sharing `P`, has rank

\[
\min(3q,\dim K(P)).
\tag{5}
\]

Here genericity is a conclusion from a constructed nonzero minor and the independent block parameter spaces; it is not an assumption that the three-row images are arbitrary planes.

## 2. Schur maps without row-chart ambiguity

One may avoid local Schur coordinates entirely. Before eliminating the radial equations, let `V` be the fixed space of all one-block strip/corner variables `p_i,q_i,c_i`, of dimension

\[
d=a(2h+1).
\]

In either regime below, the number of actual surplus rows is `gamma=4k-a*nu=3`, where `nu=2h-a+2`. The radial and mixed head equations form a system

\[
H_p v + B_p F=0,
\qquad v\in V,\quad F\in K(P),
\tag{6}
\]

with `d+3` scalar equations. On the admissible open, `H_p` has rank `d`. Thus

\[
Q_p=\mathbb C^{d+3}/\operatorname{im}H_p,
\qquad\mathcal S_p(F)=[B_pF]
\tag{7}
\]

is intrinsic. Clearing the known nonzero slope and first-basis denominators makes all displayed matrices polynomial on an affine chart.

For a fixed block `p`, the condition that (7) have rank at most two on a three-plane `S` is closed on `Gr(3,K(P))`: it is the zero locus of the determinant of the induced map from the tautological rank-three bundle to the fixed three-dimensional quotient `Q_p`. In raw coordinates it is equivalently

\[
\operatorname{rank}[H_p\mid B_pS]\le d+2.
\tag{8}
\]

One cannot replace the admissible open by a single arbitrarily chosen row-minor chart when checking invariance. We use the full intrinsic rank-`d` open. Its translates are automatically contained in the same open.

## 3. The closed projective locus of universally bad three-planes

Let

\[
\mathcal B(P)=\{S\in\operatorname{Gr}(3,K(P)):
\operatorname{rank}(\mathcal S_p|_S)\le2
\text{ for every admissible }p\}.
\tag{9}
\]

It is an intersection of closed subsets (8), hence closed in the Grassmannian and projective. No compactness of the head-parameter open is needed.

Let `G_A` be the group of linear maps of `A=A_0 direct_sum U_A` of the form

\[
g_A=\begin{pmatrix}I&f\\0&t\end{pmatrix},
\qquad f\in\operatorname{Hom}(U_A,A_0),
\]

where `t` lies in a triangular subgroup of `GL(U_A)`. Define `G_B,G_C` similarly. Choose the triangular orientation so that the induced action on the unused dual basis can replace index `j` by a smaller index. The product

\[
G=G_A\times G_B\times G_C
\tag{10}
\]

is a connected solvable affine algebraic group. Use the contragredient action `F -> (g^{-1})^*F` on covariant tensors. The group fixes every mark (1) pointwise. It preserves `K(P)` and the actual pure-block family. In the two long factors, extend the transformation by the identity on the head coordinates; in the first factor, arbitrary pure first bases are allowed. Transport of the literal conormal equations therefore shows that `G` preserves (9).

If (9) were nonempty, the Borel fixed-point theorem would give a `G`-fixed point in it, namely a `G`-invariant three-dimensional subspace of `K(P)`.

The external theorem used here is the standard fixed-point theorem for a connected solvable linear algebraic group acting on a nonempty complete variety. A checked source is J. S. Milne, *Algebraic Groups*, 2022 corrected edition, Chapter 17, Corollary 17.3, with the smooth connected standing hypotheses immediately before it:

https://www.jmilne.org/math/Books/iAG2022.pdf

No stronger theorem about secant nondefectivity is being imported.

## 4. A fixed three-plane must use only the unused dual factors

Let `S` be a `G`-invariant subspace of dimension three. We claim that

\[
S\subseteq W.
\tag{11}
\]

Suppose some `F in S` has a nonzero contraction `F(x,-,-)` for `x in A_0`. For every `lambda in Ann(A_0)`, the rank-one shear

\[
g(v)=v+\lambda(v)x
\]

fixes `A_0` pointwise and belongs to `G_A`. Since `lambda(x)=0`, it is invertible with inverse `I-x lambda`. Pullback by `g` is the chosen group action of `g^{-1}`, so invariance gives

\[
(g^*-I)F=\lambda\otimes F(x,-,-).
\tag{12}
\]

As `lambda` ranges over the three-dimensional space `Ann(A_0)`, (12) supplies a three-dimensional subspace of `S`. Every one of those tensors vanishes when the first argument lies in `A_0`, whereas the original `F` does not. Thus `dim S>=4`, a contradiction. Therefore every `F in S` annihilates `A_0` in its first argument.

Apply the same argument to `B_0` and `C_0`. This proves (11). Notice that the proof uses exactly the three unused directions in each factor. It does not assume that the marks span all of `A_0,B_0,C_0`.

## 5. Classification of the fixed three-planes in W

The product of the diagonal tori in the three unused factors has pairwise distinct weights on the `27` coordinate tensors `ijk`. A torus-invariant subspace is consequently spanned by coordinate tensors. Triangular invariance makes their index set a lower order ideal in the product of the three chains `{1,2,3}`.

A nonempty lower order ideal of cardinality three must contain `111`. If it contains an index at least three in one factor, it must contain the three consecutive points on that axis and nothing else, giving AA, BB, or CC. Otherwise its two other elements must be distinct immediate successors of `111`, giving AB, AC, or BC. An element having two indices at least two would force all four corners of a two-by-two rectangle and is impossible in a three-element ideal.

Thus the six subspaces in Section 1 are the complete list of `G`-fixed points of `Gr(3,K(P))`. They all lie in `K(P)` by (2).

The six detector hypotheses exclude every possible fixed point of (9). The Borel fixed-point theorem therefore forces `mathcal B(P)` to be empty.

## 6. From no bad three-plane to optimal stacking

If `dim S>=3`, choose a three-plane `S'` inside it. Emptiness of (9) gives an admissible block whose restriction to `S'`, and hence to `S`, has rank three.

If `dim S=2` and every block had rank at most one on it, extending `S` to a three-plane would give rank at most two there for every block, contradicting (9). Thus some block has rank two on `S`. The analogous extension argument treats `dim S=1`. The zero subspace is trivial. This proves (4).

Choose head blocks successively. If the residual core kernel after some blocks is `S`, choose the next block using (4). Its dimension falls by `min(3,dim S)`. Thus a `q`-block stack attaining (5) exists. Its corresponding maximal minor is nonzero on the product of the `q` independent actual block parameter spaces.

The separate cross-head reconstruction determinants are nonzero polynomial opens on that same product, as in the earlier exact mixed-core reduction. They coexist with the stack minor by irreducibility. This gives the conclusion for the original literal tangent equations, not only an independently assembled quotient model.

## 7. Six certificates may begin at different mark specializations

For uniform constructions it is convenient to establish the six tests at different specialized marks, while keeping the subspaces `A_0,B_0,C_0` and unused dual bases fixed. This is legitimate as follows.

Let

\[
\mathcal P=(A_0\times B_0\times C_0)^k
\]

be the irreducible restricted actual-mark space. For each of the six fixed test planes, suppose one exhibits a pair `(P_j,p_j)` at which both the homogeneous rank-`d` condition and the augmented rank-`d+3` condition hold. Fixing the block coordinates `p_j` gives a nonzero determinant polynomial in `P`, after clearing the nonzero denominators. Its nonvanishing defines a nonempty open in `mathcal P`.

Intersect the six opens and the exact-core-dimension open. A single common mark tuple belongs to all of them. It satisfies all six tests simultaneously, with the six already chosen blocks. Therefore Theorem A applies to this common tuple.

This argument does not let the mixed points vary from one block to another in the final construction. They vary only during separate proofs that six polynomials on the same parameter space are nonzero.

It is essential that every test establishes homogeneous injectivity. An arbitrary three-row array obtained after an unproved elimination is not a certificate. A full rank-`d+3` square augmented matrix `[H_p | B_pS]` does establish it automatically: its first `d` columns are a subset of an independent set, so `rank H_p=d`. If only a reduced three-by-three Schur determinant is supplied, the homogeneous elimination must separately have a proved nonzero pivot minor.

## 8. The exact core dimensions in the two surplus-three square regimes

### 8.1. Three free modes: a=4u+3

Let

\[
u\ge3,\quad a=4u+3,\quad h=2u+2,\quad k=3u+3.
\]

Then `k<=a-3`, so the first factors of the restricted marks can be independent inside `A_0`. Their long factors lie in spaces of dimension `h-3`.

For each mark, the quotient of `B_0 tensor C_0` by its intersection with the full matrix tangent has dimension `(h-4)^2`. The other `k-1` generic products have independent images if

\[
k-1=3u+2\le(2u-2)^2=(h-4)^2.
\tag{13}
\]

This holds for `u>=3`: the difference is `4u^2-11u+2`, equal to five at `u=3` and increasing thereafter. To spell out the core calculation, let `E` be the span of the `k` marked products `y_l tensor z_l`. Modulo the matrix tangent `B tensor z_l + y_l tensor C`, the other `k-1` generic products have independent images in `(B_0/<y_l>) tensor (C_0/<z_l>)`, whose dimension is `(h-4)^2`. The independence condition is a nonempty open because rank-one products span this quotient; the finitely many conditions for all `l` coexist. Thus `dim E=k`, and its intersection with that tangent is exactly the line through `y_l tensor z_l`.

Use the independent `x_l` as the first `k` first-factor basis vectors. A first-coordinate slice indexed outside these marks has `k` independent conditions from `E`; a slice indexed by mark `l` has `k+2h-2` conditions from the sum of `E` and its matrix tangent. This proves that the exact mixed-core conormal dimension is

\[
Z=a(h^2-k)-2k(h-1)=16u^3+20u^2+u-3.
\tag{14}
\]

Assuming the six actual certificates, optimal stacking would therefore prove full tangent span for

\[
q\ge\lceil Z/3\rceil,\qquad m=h+2q,\qquad r=aq+k.
\tag{15}
\]

The slack equals `3q-Z` and lies below `a+2m-2=4q+8u+5`, so this count is exactly the expected ceiling. The arbitrary-dimensional conclusion (15) depends on uniform certificates, not on numerical checks of a finite range of `u`.

The already available unrestricted strip-injectivity theorem alone does not prove that its open intersects this smaller mark-support space. The actual six augmented certificates must resolve that point. The dimension calculation (14) does establish the separate core-rank open here.

### 8.2. One free mode: a=4u+1

The same criterion also applies, without any change to Sections 1–7, when

\[
u\ge3,\qquad a=4u+1,\qquad h=2u,\qquad k=u+1.
\tag{16}
\]

Here `nu=2h-a+2=1` and `gamma=4k-a*nu=3`. Thus each single head block again has exactly three Schur rows. The first-factor capacity is `k=u+1<=4u-2=a-3`. The restricted core condition becomes

\[
k-1=u\le(2u-4)^2=(h-4)^2,
\tag{17}
\]

which holds at `u=3` and strictly increases in margin thereafter. Consequently the same product-projection argument gives

\[
Z=a(h^2-k)-2k(h-1)=16u^3-4u^2-7u+1.
\tag{18}
\]

Six uniform actual detectors would imply full tangent span whenever

\[
q\ge\lceil Z/3\rceil,\qquad m=2u+2q,\qquad r=(4u+1)q+u+1.
\tag{19}
\]

The expected-count denominator is `a+2m-2=4q+8u-1`. The excess of the proposed tangent count over the ambient dimension is `3q-Z`, which is nonnegative and smaller than this denominator throughout (19), so `r` equals the expected ceiling. The base finite-gadget size is `a=13,h=6,k=4`; the three reserved long coordinates are available in this size. Statements about actual detector determinants remain a separate input, just as in Section 8.1.

## 9. Status and relation to the earlier obstruction

The six-plane criterion, its projective closedness, group invariance, fixed-point classification, and dimension calculation are proved in this note. The six uniform actual determinant certificates are a separate required input and are not claimed here.

The old star/extra detector and its pointwise-hyperplane orbit have rank at most one on an entire subspace of the form `A* tensor beta tensor chi`; this obstructs deriving (4) from that orbit alone. The present reduction exposes exactly the AA test that such an orbit misses. It neither ignores that obstruction nor treats linear family span as optimal stacking.

The use of codimension-three supports ensures the list of invariant tests is finite. With only one unused direction per factor, invariant three-planes can contain arbitrary directions in the marked wings, and the analogous test list is not just six fixed coordinate planes.
