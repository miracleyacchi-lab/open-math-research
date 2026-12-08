# Actual radial overflow and a controlled fork normalization

2026-12-08 JST. New symbolic calculations toward the pre-tail problem. These lemmas use the actual radial and mixed-head equations copied in
`../sources/EXTENDED_CORE_BORDER_AND_SCHUR.md` and the low-degree interpolation calculation in
`../sources/UNIFORM_INTERPOLATION_IDENTITY.md`.
They do not assert full-rank detectors for every fork ideal or closure of the original parent.

## 1. Exact homogeneous strip coefficients

Let `a=2s+1`, `s>=3`, with distinct nonzero nodes `t_i` and head slopes `t_i^2`. Use the inherited monomial tails

\[
Z=(t^3,\ldots,t^{s+1};t),\qquad
Y=(t^{s+1},\ldots,t^{2s-1};t^3),
\]

where the final coordinate is star. Put `D_t f(X)=(f(X)-f(t))/(X-t)` and `v_i=p_i(star)`.
The unique homogeneous strip solution, after the free v_i has been specified, is

\[
\begin{aligned}
q_i(\mathrm{star})&=t_i^{-3}v_i,\\
p_i(Z_3)&=-t_i^{-2}v_i,\qquad
p_i(Z_4)=-t_i^{-3}v_i,\\
p_i(Z_d)&=0\quad(d\ne3,4),\qquad
q_i(Y_d)=0,\qquad c_i=0.
\end{aligned}
\tag{1}
\]

Here Z_d and Y_d denote the reserved coordinates assigned those powers. Substitution into the polynomial radial equation reduces to

\[
1-t^{-2}D_tX^3-t^{-3}D_tX^4
+t^{-3}(X+t)D_tX^3=0,
\]

which follows from `D_t X^4=X D_t X^3+t^3`. Uniqueness follows from the already proved independent reserved/corner columns.

For arbitrary actual mixed long vectors y_l,z_l, the four homogeneous mixed rows, after replacing `v_i=t_i^3 w_i`, are therefore

\[
\begin{aligned}
&x_{il}\bigl(z_{l,*}t_i^3-z_{l,3}t_i-z_{l,4}\bigr),\\
&x_{il}\bigl(z_{l,*}t_i^4-z_{l,3}t_i^2-z_{l,4}t_i\bigr),\\
&x_{il}y_{l,*},\qquad x_{il}y_{l,*}t_i^2.
\end{aligned}
\tag{2}
\]

Thus the homogeneous map ignores every Y coordinate except star and every Z coordinate except star, Z_3 and Z_4. Adding marked components in the other coordinates preserves this homogeneous matrix exactly. More general small perturbations still preserve an already nonzero homogeneous minor by openness.

## 2. The actual functional above the old degree cutoff

Set `n=2s`, fix a slice i, write `t=t_i`, and put

\[
P_i(X)=\prod_{j\ne i}(X-t_j).
\]

Let L_t be the following formal linear functional on all polynomials:

\[
L_t(X^d)=
\begin{cases}
1,&d=0,\\
-t,&d=1,\\
0,&2\le d\le s,\\
(-1)^{d-s-1}t^d,&d\ge s+1.
\end{cases}
\tag{3}
\]

Its restriction to degree at most n-1 is the inherited radial annihilating functional. For an arbitrary polynomial f, the actual functional of its evaluations at the other n nodes is exactly

\[
\boxed{\ell_i(f)=L_t\bigl(\operatorname{rem}_{P_i}f\bigr).}
\tag{4}
\]

Indeed f and its remainder have identical values at those nodes, and interpolation of degree at most n-1 is unique. Consequently a high-degree monomial may not simply be substituted into the last line of (3).

Write E_r for the r-th elementary symmetric polynomial of **all a nodes**, with E_0=1. These coefficients are common to every slice. Define

\[
\boxed{A(t)=E_n+(-1)^{s-1}
\sum_{\substack{0\le r\le s-1\\r\equiv s-1\ (2)}}
E_r t^{n-r},}
\tag{5}
\]

\[
\boxed{B(t)=-E_{n+1}+(-1)^s
\sum_{\substack{0\le r\le s\\r\equiv s\ (2)}}
E_r t^{n+1-r}.}
\tag{6}
\]

Then

\[
L_t(P_i)=A(t),\qquad L_t(XP_i)=B(t).
\tag{7}
\]

To prove these identities, let e_r be the elementary symmetric polynomials of the other n nodes. Expansion of the monic even-degree polynomial P_i gives

\[
L_t(P_i)=e_n+t e_{n-1}
+(-1)^{s-1}\sum_{k=0}^{s-1}e_k t^{n-k},
\]

\[
L_t(XP_i)=-t e_n
+(-1)^s\sum_{k=0}^{s}e_k t^{n+1-k}.
\]

Now `e_n+t e_(n-1)=E_n`, `t e_n=E_(n+1)`, and
`e_k=sum_(j=0)^k (-t)^j E_(k-j)`. Substituting the last formula into either sum leaves exactly the displayed parity subsequence: each inner alternating sum is one or zero. This proves (5)–(7).

### First two overflow columns

Take `p=s+1+b`, `0<=b<=s-2`, and `3<=L<=s+1`. Put

\[
N=p+L-2,\qquad
c(b,L)=\left\lfloor\frac{L+(b\bmod2)}2\right\rfloor-1.
\]

The formal functional satisfies

\[
L_t(D_tX^pD_tX^L)=c(b,L)t^N
\tag{8}
\]

even when N exceeds n-1. This is a formal identity, not yet the actual evaluated response. Its proof sums the triangular coefficient sequence: the low terms contribute -1, and the alternating high terms contribute `floor(L/2)` for even b and `ceil(L/2)` for odd b. The hypotheses `p>=s+1` and `L<=s+1` ensure this description of the low truncation.

Polynomial division now gives the actual responses

\[
\boxed{
\ell_i(D_tX^pD_tX^L)=
\begin{cases}
c(b,L)t^N,&N\le n-1,\\
c(b,L)t^n-A(t),&N=n,\\
c(b,L)t^{n+1}-B(t)-(E_1+t)A(t),&N=n+1.
\end{cases}}
\tag{9}
\]

For N=n the quotient is one. For N=n+1 the product has leading terms `X^(n+1)+2t X^n`; P_i has next coefficient `-e_1`, so its quotient is `X+e_1+2t=X+E_1+t`. This proves (9). The inhomogeneity in the starred relation is (9) multiplied by `alpha_i t_i^-3`.

These formulas reduce the additional node dependence to common symmetric coefficients. They do not preserve the old independent scaling law for separate gadgets: moving one group's nodes changes the E_r in every row. A determinant proof must account for that coupling.

## 3. Only two overflow columns at reserve rho=s-1

Suppose a product-chain lower ideal I has cardinality `rho=s-1`. Let J be its projection to the two long indices. Under the adaptive Ferrers assignment, the offsets d run from zero to |J|-1 and the product degree is `s+3+d`. Therefore:

- If `|J|<=rho-2`, all columns remain below the original degree cutoff.
- If `|J|=rho-1`, only the last projected column has degree n. There is exactly one extra first-index cell, necessarily the first-index-one cell over the origin.
- If `|J|=rho`, every first index is zero and only the last two projected columns have degrees n and n+1.

There is one coordinate-list exception to the old assignment: the pure C-axis of length rho uses all s-1 reserved C slots, including power3. For this ideal choose the single used B slot to have power s+2, and assign C powers `3,...,s+1`. The coefficients are then `c(1,L)=floor((L+1)/2)-1>=1`. The degrees again run through s+3,...,2s+1, with precisely the same two overflow levels.

All other Ferrers diagrams have C width at most s-2, so their old powers `4,5,...` fit the available list. Thus this reserve size does not require control of arbitrarily high overflow. Formula (9) handles every exceptional column. It remains to prove that the actual augmented detector minors stay nonzero after these replacements; the formulas alone do not prove this rank assertion.

## 4. Controlled normalization for ideals omitting a marked leaf

Here the regime is nu1, and the k mixed first vectors X_l are assumed independent. Work first with normalized independent long marks, with a marked basis vector for each label and an unused complementary basis. Let S be a coordinate plane of core tensors whose first covectors annihilate all first marks. Assume that its set of used marked B leaves omits a label b0, and its set of used marked C leaves omits a label c0.

Choose a star coordinate in B, k-1 distinct reserved coordinates f_l for `l!=b0`, and h-k further coordinates u_j. Define a degeneration of actual mixed B factors by

\[
Y_{b0}(\epsilon)=\mathrm{star},\qquad
Y_l(\epsilon)=\mathrm{star}+\epsilon f_l\quad(l\ne b0).
\tag{10}
\]

For epsilon nonzero these factors are independent. Complete them with the u_j to a basis. The covectors dual to the marked factors are

\[
\beta_l(\epsilon)=\epsilon^{-1}f_l^*\quad(l\ne b0),
\qquad
\beta_{b0}(\epsilon)=\mathrm{star}^*
-\epsilon^{-1}\sum_{l\ne b0}f_l^*.
\tag{11}
\]

The unused covectors are simply u_j*. Repeat this construction in C with the omitted label c0. It is legitimate to choose b0 and c0 differently, because the two long-factor basis changes are independent; the actual labels of the full marked triples are retained.

Since the exceptional covectors in (11) do not occur in S, rescaling each used marked covector by epsilon makes every selected basis tensor independent of epsilon. The limiting plane S0 therefore has the same dimension as S and lies in the tensor span of reserved long covectors, all annihilating the collapsed star marks. In particular the limiting plane has not been silently collapsed in dimension.

Suppose an actual pure block at epsilon=0 has injective homogeneous strip map and its augmented map is injective on S0. Then a corresponding nonzero minor persists for sufficiently general nonzero epsilon. This assertion uses the original radial and mixed-head equations, including both core-tail corrections. The selected tensor columns are fixed after the stated column rescalings, so the minors are regular functions of epsilon near zero.

At nonzero epsilon, transport the entire configuration by the invertible basis changes sending the independent long marks back to their normalized basis vectors. Transport the conormal plane contragrediently. It is exactly the prescribed normalized coordinate plane S, up to nonzero rescaling of its basis tensors. Thus the actual normalized marks admit a detector on S.

Independent first marks can be normalized in the same way: an independent collection of selected first covectors in their annihilator extends to a dual basis. This is a genuine change of basis of actual factors and covectors, not an identification of unrelated residual planes.

The required hypothesis that S belongs to the normalized mixed core must be retained. It holds, for example, when every selected tensor has at most one marked long factor and has an unused first covector. Under the degeneration, this remains true for nonzero epsilon. A factor with a used marked B leaf contributes `beta(Y_l)=epsilon*delta` in the rescaled coordinates, so its formerly absent core-tail correction is an actual O(epsilon) term and is included in the persistence argument.

### Scope of the lemma

This is a conditional transfer lemma: a nonzero detector for the **entire limiting plane S0** is required. Mere spanning by separate row families or separate success on individual tensors is insufficient. Different ideals may use different degenerations, but their normalized marks and coordinate plane definitions are fixed after transport.

When an ideal uses every marked B leaf, no b0 exists. Then the exceptional covector in (11) is present, and the preceding rescaling argument does not preserve the whole plane as a plane of reserved covectors. In particular the full face `alpha0 tensor B* tensor chi0` contains a star-direction tensor. Bounded-profile or bounded-cell arguments do not remove that tensor. It needs its actual core-tail correction.

## 5. The exceptional star-direction detector

At collapsed star marks, let

\[
F=\alpha\otimes\mathrm{star}_Y^*\otimes\chi_L,
\qquad 3\le L\le s-1,
\]

where chi_L selects the Z-tail power L and alpha annihilates every mixed first vector. The product `D_t X^3 D_t X^L` has degree at most s. Its constant and linear terms give

\[
\ell_i(D_t X^3D_t X^L)=-t^{L+1}.
\]

Consequently

\[
q_i(\mathrm{star})=t_i^{-3}p_i(\mathrm{star})
-\alpha_i t_i^{L-2}.
\tag{12}
\]

The row2 core-tail correction vanishes because chi_L annihilates the marked Z star. The row4 radial inhomogeneity is `-alpha_i t_i^L`, but its core-tail correction is `F_i(y_l,Z_i)=+alpha_i t_i^L`; they cancel exactly. In the four-row block convention, the actual detector input is therefore

\[
\boxed{(0,\ 0,\ -X D^{L-2}\alpha,\ 0),}
\tag{13}
\]

where `D=diag(t_i)` and `X alpha=0`. This differs from a reserved-reserved tensor, whose input has both third and fourth row blocks. The cancellation is why omitting the core-tail term would give a false detector model for a full B face.

Equation (13) is an exact useful reduction, not a proof that this exceptional column is independent of the other face columns. Detecting the full face still requires a nonzero augmented minor with (13) and all its reserved-direction columns included simultaneously.

## Status

Equations (1), (4), (9), and (13), together with the controlled normalization lemma, are symbolic actual-factor statements. The first two overflow levels suffice at reserve s-1. What remains open in this note is the joint determinant assertion after overflow and, for full fork faces, independence of the exceptional star column. The equal-reserve obstruction at width a^2 is separate and is not contradicted by these interpolation formulas.
