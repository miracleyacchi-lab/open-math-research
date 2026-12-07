# Independent audit of the interpolation identity and Borel reduction

2026-12-07. This note audits the mathematical transitions in `root/UNIFORM_INTERPOLATION_IDENTITY.md` and `literature/BOREL_SIX_PLANE_REDUCTION.md`. The exact finite-gadget arithmetic is independently handled by the separate certificate replay. No finite numerical experiment is used to establish a claim for all dimensions here.

## 1. The scalar radial equation and its sign

Let `a=2s+1`, `s>=6`, and fix a slice with node `t=t_i`. The two head slopes are `t_i` and `t_i^2`. Put

\[
D_t X^d=\frac{X^d-t^d}{X-t}.
\]

The literal radial equation is

\[
p_i\!\left(\frac{Z_j-Z_i}{t_j^2-t_i^2}\right)
+q_i\!\left(\frac{Y_j-Y_i}{t_j-t_i}\right)+c_i
=-F_i\!\left(\frac{Y_j-Y_i}{t_j-t_i},
\frac{Z_j-Z_i}{t_j^2-t_i^2}\right).
\]

Multiplying by `X+t` at `X=t_j` gives exactly

\[
p_i(D_tZ(X))+(X+t)q_i(D_tY(X))+c_i(X+t)
=-F_i(D_tY(X),D_tZ(X)).
\tag{A1}
\]

The factor `X+t` on the right cancels the denominator in the second argument of the bilinear form. There is no further factor or sign correction.

The reserved homogeneous columns are `X+t`, the `D_tX^d` for `3<=d<=s+1`, and the `(X+t)D_tX^d` for `s+1<=d<=2s-1`. They have distinct highest degrees `1,...,2s-1`. Together with the starred `p` column `1` they form a basis of polynomials of degree at most `2s-1`. Their evaluations at the other `2s` distinct nodes therefore remain a basis.

## 2. The annihilating functional

Let `ell` annihilate all reserved columns and satisfy `ell(1)=1`. The column `X+t` gives `ell(X)=-t`. Successively applying the columns `D_tX^3,...,D_tX^(s+1)` gives `ell(X^d)=0` for `2<=d<=s`, because their constant and linear contributions cancel.

For the remaining columns,

\[
(X+t)D_tX^d=X^d+2tX^{d-1}+\cdots+2t^{d-1}X+t^d,
\]

so the values for `s+1<=d<=2s-1` obey

\[
\ell(X^d)+2\sum_{e=s+1}^{d-1}t^{d-e}\ell(X^e)-t^d=0.
\]

Induction yields

\[
\ell(X^d)=(-1)^{d-s-1}t^d.
\tag{A2}
\]

The starred `q` column is

\[
(X+t)D_tX^3=X^3+2tX^2+2t^2X+t^3,
\]

whose functional value is `-t^3`. The starred `p` value is `1`. If `v_i=p_i(star)`, applying `ell` to (A1) therefore gives

\[
q_i(star)=t_i^{-3}v_i+
t_i^{-3}\ell(F_i(D_tY,D_tZ)).
\tag{A3}
\]

This independently checks the sign in the proposed identity.

## 3. All five inhomogeneous terms

For `D_tX^p D_tX^l`, let `c_d` count the pairs `(b,c)` with `0<=b<p`, `0<=c<l`, `b+c=d`. Its degree-`d` coefficient is `c_d t^(p+l-2-d)`. Since `c_0=1,c_1=2`, equations (A2) and the low-degree values give

\[
\ell(D_tX^p D_tX^l)
=t^{p+l-2}
\left[-1+\sum_{d=s+1}^{p+l-2}(-1)^{d-s-1}c_d\right].
\]

The required constants are, in order:

| `(p,l)` | High-degree coefficients | Signed total | Result in (A3) |
|---|---|---:|---|
| `(s+1,4)` | `3,2,1` | `-1+3-2+1=1` | `alpha_i t_i^s` |
| `(s+2,4)` | `4,3,2,1` | `-1+4-3+2-1=1` | `alpha_i t_i^(s+1)` |
| `(s+3,4)` | `4,4,3,2,1` | `-1+4-4+3-2+1=1` | `alpha_i t_i^(s+2)` |
| `(s+1,6)` | `5,4,3,2,1` | `-1+5-4+3-2+1=2` | `2 alpha_i t_i^(s+2)` |
| `(s+1,5)` | `4,3,2,1` | `-1+4-3+2-1=1` | `alpha_i t_i^(s+1)` |

The largest polynomial degree is `s+5`, which is at most `2s-1` precisely in the needed range `s>=6`. Thus the computation is valid before any reduction modulo an interpolation polynomial and is independent of the positions of all other nodes. The reserved monomial coordinates exist throughout that range.

Every mixed long vector in the finite gadget is supported on `star,E`, or on `star` alone in the one-mode case. Both selected reserved covectors vanish on it. Hence both literal mixed-head core corrections `F_i(Y_i,z_l)` and `F_i(y_l,Z_i)` vanish for all six test planes. The resulting finite matrix therefore uses the actual mixed-head equations.

## 4. Exact matrix scaling and padding

The one-mode raw homogeneous rows for a mixed first coefficient `x_il` are

\[
x_{il}(1,t_i,t_i^{-3},t_i^{-1}).
\]

The saved one-mode gadget uses the invertible variable change `v_i=t_i^3 w_i`, giving rows

\[
x_{il}(t_i^3,t_i^4,1,t_i^2).
\]

This is a column rescaling of the homogeneous matrix; it leaves its column image and its left kernel unchanged. The inhomogeneous matrix remains `(0,0,x_il,x_il t_i^2)` per mark. Thus this difference in the displayed matrices is legitimate and does not alter the Schur determinants.

For the four-slice one-mark padding, the homogeneous matrix has row exponents `0,2,3,4` after a row permutation. It is invertible for distinct positive nodes. One direct proof is that its generalized Vandermonde determinant equals the ordinary Vandermonde determinant times the elementary symmetric polynomial of degree three in the four nodes. This latter factor is positive. The three-mode padding additionally splits the two `E` variables into two disjoint pairs; the corresponding two-by-two determinants have factors `t_j-t_i` or `t_j^2-t_i^2`, both nonzero for distinct positive nodes. The actual padding matrices are therefore square and invertible.

Extending the three unused first covectors by zero on all new slices makes every added inhomogeneous detector column zero there. Together with the block decomposition of the mixed-head rows, this proves that the finite surplus-three quotient is unchanged by padding. Equation (A2), recalculated with the full new value of `s`, supplies the required changed exponent; it does not assume the old interpolation functional remains fixed.

## 5. Borel reduction: critical logical points

The universal bad locus is the closed subset of `Gr(3,K)` on which every actual admissible block has rank at most two. Its definition uses the full rank-`d` open for the literal homogeneous map, with intrinsic quotient by its column image. It does not fix one elimination chart. This ensures invariance under the pointwise stabilizers of the three codimension-three supports.

The group is explicitly a product of semidirect products of additive shear groups and triangular groups in `GL_3`. Over the complex numbers it is smooth, connected and solvable. A closed projective bad locus, equipped with its reduced structure, would therefore contain a fixed point by the Borel fixed-point theorem. The checked source is J. S. Milne, *Algebraic Groups*, CUP 2022 corrected file, Corollary 17.3, printed page 353:

https://www.jmilne.org/math/Books/iAG2022.pdf

For a fixed three-plane `S`, a tensor with nonzero contraction on a marked support produces three independent shear differences, one in each unused covector direction. The original tensor lies outside their span, contradicting `dim S=3`. Repeating in the three factors puts `S` inside the unused `3 by 3 by 3` product. Diagonal torus invariance makes `S` a coordinate subspace; triangular invariance makes its coordinates a lower order ideal. There are exactly six three-element ideals, namely the six planes listed in the reduction.

None of this requires the actual first marks to span the chosen `A_0`. The argument uses all maps fixing the larger chosen support pointwise; those maps automatically fix the marks. This is why both the rank-12 mark configuration in a 15-dimensional first factor and the rank-4 mark configuration in a 13-dimensional first factor are allowed.

The reduced three-by-three determinant tests require independently established homogeneous injectivity. In contrast, a full square augmented determinant with `d+3` columns establishes homogeneous injectivity automatically, because its first `d` columns must be independent.

## 6. One-mode parity bridge, conditional on the existing width-one theorem

For `a=4u+1`, `u>=3`, set

\[
h=2u,\quad k=u+1,\quad
Z=16u^3-4u^2-7u+1,\quad q_0=\lceil Z/3\rceil.
\]

The optimal three-row stack gives an even-width full span at every

\[
m=2u+2q,\qquad r=(4u+1)q+u+1,\qquad q\ge q_0.
\]

For the previously proved width-one lift, write `s=(a-1)/2=2u`. Its budget condition `r>=s(m-floor(s/2))` has surplus

\[
q-2u^2+u+1,
\]

which is positive for `q>=q_0,u>=3`; replacing `q_0` by `Z/3` already gives the lower bound `(16u^3-10u^2-4u+4)/3>0`.

Adding `s+1=2u+1` points at width `m+1` gives slack

\[
5q-Z+4u+2
\]

against the new expected-count denominator `4q+8u+1`. It is nonnegative in the required range and is strictly below the denominator exactly when

\[
q\le Z+4u-2.
\]

The old odd-width grid begins at

\[
M=\frac{(a-2)(a(a-2)-1)}2
=32u^3-8u^2-4u+1.
\]

The last odd width supplied by this finite bridge is `M-2`; the next value `q=Z+4u-1` corresponds to `m+1=M`. Thus the new even-width stack, this width-one bridge, and the existing odd grid cover every width

\[
m\ge 2u+2\lceil Z/3\rceil.
\]

For example, `a=13,u=3` has `Z=376,q_0=126` and onset `m=258`. This is a derived sufficient onset, conditional on the finite uniform certificates, not a claim that all smaller widths are defective.

## Audit outcome

The interpolation identity, its sign, the five coefficients, the all-dimension padding mechanism, the intrinsic Borel reduction, and the stated one-mode parity arithmetic pass this independent audit. Uniform nonvanishing of the four finite exponential-determinant families remains an exact finite certificate input; its verification is recorded separately. These ingredients concern square three-factor tensor formats over the complex numbers, not all rectangular formats or every remaining Friedland case.
