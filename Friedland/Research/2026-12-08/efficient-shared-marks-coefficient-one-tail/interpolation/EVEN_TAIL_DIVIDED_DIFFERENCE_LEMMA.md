# Even tail powers give an exact positive divided-difference response

2026-12-08 JST. A separate interpolation lemma for a possible later construction. It is not used as a geometric input in the current efficient-gadget tail proof.

## 1. Actual radial setup

Let `a=2s+1`, `s>=3`, `h=s`, with distinct positive head nodes `t_i` and second slopes `t_i^2`. Write `D_t f(X)=(f(X)-f(t))/(X-t)`. Replace the old reserved tail powers by

\[
Z:4,6,\ldots,2s,\qquad
Y:2,4,\ldots,2s-2.
\tag{1}
\]

Each list has s-1 coordinates. Keep the additional star coordinates
`Z(star)=t`, `Y(star)=t^3`.

At a fixed node t, the corner and reserved homogeneous radial columns are

\[
X+t,\quad D_tX^{2q}\ (q=2,\ldots,s),\quad
(X+t)D_tX^{2p}\ (p=1,\ldots,s-1).
\]

They span exactly

\[
\boxed{(X+t)\,\mathbb C[X]_{\le2s-2}.}
\tag{2}
\]

Indeed

\[
\frac{D_tX^{2q}}{X+t}
=\sum_{r=0}^{q-1}X^{2r}t^{2(q-1-r)}
\]

has successive even leading degrees2,4,...,2s-2, the divided Y columns have successive odd leading degrees1,3,...,2s-3, and the corner supplies degree zero. Thus all2s-1 columns are independent.

There are2s other interpolation nodes. Evaluation of degree at most2s-1 polynomials is an isomorphism there. Its normalized annihilating functional is therefore evaluation at -t on the unique interpolation polynomial.

## 2. Exact response in every degree

Put `P_i(X)=prod_(j!=i)(X-t_j)`, and define

\[
A_p(X^2,t^2)=\sum_{r=0}^{p-1}X^{2r}t^{2(p-1-r)}.
\]

For a product of even-power differences,

\[
f(X)=D_tX^{2p}D_tX^{2q}
=(X+t)^2 A_p(X^2,t^2)A_q(X^2,t^2).
\]

Lagrange interpolation at the other2s nodes gives the actual radial functional

\[
\begin{aligned}
\ell_i(f)
&=P_i(-t)\sum_{j\ne i}
\frac{f(t_j)}{(-t-t_j)P_i'(t_j)}\\
&=-P_i(-t)\sum_{j\ne i}
\frac{(t_j+t)A_p(t_j^2,t^2)A_q(t_j^2,t^2)}{P_i'(t_j)}.
\end{aligned}
\]

Consequently

\[
\boxed{\ell_i(f)=-P_i(-t)\,[t_j:j\ne i]\,
\bigl((X+t)A_p(X^2,t^2)A_q(X^2,t^2)\bigr),}
\tag{3}
\]

where the bracket is the ordinary divided difference at those2s nodes, of order2s-1. This equality includes all interpolation-overflow terms; no degree truncation has been made.

For distinct positive nodes z_1,...,z_n, the divided difference of `X^d` vanishes for `d<n-1` and equals the complete homogeneous symmetric polynomial `h_(d-n+1)(z_1,...,z_n)` for `d>=n-1`. One way to verify this identity is to expand the partial fractions of
`prod_j(1-z_j u)^(-1)` and compare coefficients. In particular every nonzero such complete homogeneous polynomial is positive.

The polynomial in the bracket of (3) has positive coefficients and degree `2p+2q-3`. Also `P_i(-t)=prod_(j!=i)(t+t_j)>0`, since its number of factors is even. Hence

\[
\boxed{\ell_i(D_tX^{2p}D_tX^{2q})<0
\quad\text{whenever }p+q\ge s+1.}
\tag{4}
\]

This strict sign is an exact consequence of positive-node divided differences, not a numerical test.

## 3. Assignment to all cells of a small lower ideal

Let I be a product-chain lower ideal of cardinality at most `s-1`. Assign the fixed long-coordinate slots in descending order:

\[
\beta_j:\quad 2p_j=2s-2-2j,
\qquad
\chi_l:\quad 2q_l=2s-2l.
\]

Every cell of I satisfies `j+l<=s-2`: the lower set below that cell already has at least j+l+1 elements. Therefore

\[
p_j+q_l=2s-1-j-l\ge s+1.
\]

Every selected scalar radial response is consequently strictly negative by (4), although all these products reach or exceed the old degree cutoff. The coordinate assignments use precisely the available lists in (1). The mixed mark covectors and the final Schur rows have not yet been specified by this observation.

## 4. Why this is not yet a replacement detector theorem

The homogeneous strip model changes. With free variable `v_i=q_i(star)`, its exact homogeneous solution is

\[
p_i(star)=0,\qquad p_i(Z_4)=-v_i,
\qquad q_i(Y_2)=-t_i v_i,
\qquad c_i=t_i^2v_i,
\]

with all other reserved coefficients zero. Substitution after division by X+t gives

\[
-(X^2+t^2)+(X^2+tX+t^2)-t(X+t)+t^2=0.
\]

Thus the homogeneous mixed rows for a mark with long coordinates y,z are

\[
-x_i z_4,\quad -x_i z_4 t_i,
\quad x_i(y_*-t_i y_2),
\quad x_i(y_*t_i^2-y_2t_i^3).
\tag{5}
\]

In particular, if all old mixed long factors are simply star, the first two row families vanish. Their homogeneous rank is at most2k, which is insufficient whenever `2k<a`. The former star-only gadget cannot be imported unchanged.

Moreover, nonzero responses on individual core tensors do not prove joint detector rank on a plane. The remaining tasks are to choose actual marks making (5) injective on all free strip variables, retain the actual mixed core-tail corrections, and prove the required simultaneous plane minors with the correct common-factor constraints.

**Status.** Equations (2)–(4) give an exact radial interpolation construction with no upper degree restriction on the selected products. Equation (5) records the changed homogeneous system and a precise reason the old marks are insufficient. No Schur-rank theorem or improvement of the current full-span bound is claimed from this lemma alone.
