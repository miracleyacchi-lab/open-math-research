# Independent review of the two-variable source-contact argument

2026-12-07. Reviewed manuscript: `/workspace/scratch/82fca10a0566/next_two_variable_contact.md`, Sections 1–6 as supplied by `/root`.

## Verdict

**Pass for the displayed excess bound, Jacobian formulas, determinant inequalities, and fixed-pair intersection theorem.** No missing bound on an unknown forest parameter is used. The three permitted dyadic classes of the five exponent are retained through the inherited `X≥4,Y≥9` input, whose proof is reproduced in `next_source_lift.md`.

The distinction between the fixed coefficient 2 and a variable factor `Z` in the five-source lift has been resolved explicitly in the manuscript: it defines `S_5=2A_{D_5}`. With this definition its Jacobian has the stated lower-left entry `Y+ε_{5,Z}`. If a different lift `S_5=ZA_{D_5}` were chosen, that entry would instead be `Y+1+ε_{5,Z}`. The current proof consistently uses the former definition.

The manuscript does not obtain a bound on `a` or compare different forests. That scope is correct. The uniqueness statement additionally has an elementary extension to every exact balance, described in Section 5 of this review; this observation does not replace the new quantitative Jacobian result.

## 1. Five-variable logarithmic derivative and leaf accounting

The row derivative with respect to `log U` is

\[
L_{p,U}=(1+1/P_p)\left(w_p+\sum_qL_{q,U}\right).
\]

Expanding through the unique ancestor path gives exactly

\[
\epsilon_{F,U}=\sum_vw_v(B_v-1).
\]

At `(2,5)`, the same actual-label ancestor product as in the binary-variable argument has `B_v<(v+1)/(v−1)`. The strict positive inequality follows when at least one `w_v` is positive; zero total five-charge gives zero on both sides and is handled separately.

For each selected-child path, the true row gives

\[
p_i+1\ge2\cdot5^{w_i}p_{i-1},\qquad
p_i-1\ge5^{w_i}(p_{i-1}-1).
\]

The inequality `w≤(5^w−1)/4` holds also for `w=0`. Consequently the weighted sum telescopes with coefficient `1/4`, giving exactly the leaf contribution `(w_ℓ+1/4)/(ℓ−1)` and the final negative term `−1/[4(p_k−1)]` written in the manuscript.

The two complete-grid sums are correct:

\[
\sum_{h\ge2}\frac{1/4}{2^h-2}
\le\frac18+\frac13\sum_{h\ge3}2^{-h}
=\frac5{24},
\]

and

\[
\begin{aligned}
\sum_{h,w\ge1}\frac{w+1/4}{2^h5^w-2}
&\le\frac54
\left(\sum_{h\ge1}2^{-h}\right)
\left(\sum_{w\ge1}(w+1/4)5^{-w}\right)\\
&=\frac54\left(\frac5{16}+\frac1{16}\right)
=\frac{15}{32}.
\end{aligned}
\]

Their sum is `65/96`; the ancestor-product factor 2 gives `65/48`. No finite leaf search is used. Enlarging the set to composite leaf candidates only increases the estimate. Empty forests and pure forests remain covered with excess zero.

## 2. Uniformity on the quadrant

For `z≥2,u≥5`, the recursion makes every `P_p(z,u)` positive, strictly increasing in `z`, and nondecreasing in `u`. Each ancestor product therefore decreases or stays fixed when either variable increases. Since the weights `h_v,w_v` are nonnegative, both excesses are bounded above throughout the quadrant by their values at `(2,5)`.

The true degrees in each variable are preserved under the row recursion. In particular, for each fixed `z≥2`, `S_2(z,u)` has degree `X` in `u` and positive leading coefficient. To see that specialization cannot remove its top term, induct from pure child subtrees, which specialize to positive constants, and then from charged subtrees, whose top coefficient is a positive product. Subtracting 1 cannot cancel a top term of positive degree. This verifies the degree claim used for existence of the curve in Section 5 of the manuscript.

## 3. Jacobian and its quantitative determinant

With the manuscript's source definitions, direct differentiation gives

\[
J=\begin{pmatrix}
-Y+z_2+\delta_a&X+u_2\\
Y+z_5&-X+u_5+\delta_e
\end{pmatrix}.
\]

The direct source charge `U^c` is correctly included in `X`; it adds no excess. The coefficient 2 in `S_5` contributes no logarithmic derivative.

The numerical comparisons are exact:

\[
-9+\frac{197}{24}+\frac12=-\frac7{24},
\qquad
-4+\frac{65}{48}+\frac15=-\frac{587}{240}.
\]

Thus both diagonal entries are negative. Their absolute values are strictly below `Y` and `X`, respectively, because the correction terms include the strictly positive `δ_a,δ_e`. The off-diagonal entries are at least `X,Y`. Hence `det J<0` throughout the quadrant.

Writing `A=z_2+δ_a`, `B=u_5+δ_e`, the direct expansion is

\[
\det J=-X(A+z_5)-Y(B+u_2)+AB-u_2z_5.
\]

This equals the manuscript's rearrangement

\[
-X(z_2+z_5+\delta_a)
-(Y-A)(u_2+u_5+\delta_e)-u_2(z_5+A).
\]

The middle subtracted term is strictly positive; all other omitted terms are nonnegative. At the base point, the independently checked decay/integral estimate yields

\[
\log F(P)
=\int_2^\infty\epsilon_{P,Z}(r,5)\frac{dr}{r}
\le\epsilon_{P,Z}(2,5)=z_2+z_5.
\]

Consequently `det J<−X log F(P)<0` follows with the indicated strictness. The ordinary forest is nonempty, so `F(P)>1`. The argument does not require a limiting family of forests.

## 4. The intersection argument in the manuscript

For each fixed `z≥2`, the function `f(z,u)` is strictly increasing in `u`, has `f(z,5)≤0`, and tends to positive infinity because its numerator has positive degree `X`. It therefore has exactly one zero `u=U(z)≥5`. The implicit-function theorem applies because `f_t>0`, with the ordinary one-sided interpretation at the boundary `z=2`.

The slope calculation is correct:

\[
\frac{d\log U}{d\log z}=-\frac{f_s}{f_t}\in(0,Y/X),
\]

and along that curve

\[
\frac{d}{d\log z}g(z,U(z))
=g_s-g_t\frac{f_s}{f_t}
=-\frac{\det J}{f_t}>0.
\]

Its only zero is thus at the initial point `(2,5)`. No existence statement about any hypothetical H2 forest is inferred; the proposition is about the fixed pair of polynomials attached to one such forest if it exists.

## 5. Additional all-branches proof of intersection uniqueness alone

The fixed-pair uniqueness conclusion is actually valid for every exact balance (E), without the large-`e` small-charge exclusion. Multiplying all true rows with the manuscript's direct factors gives

\[
S_2(Z,U)S_5(Z,U)\prod_{p\in P}(P_p(Z,U)+1)
=2Z^aU^e\prod_{p\in P}P_p(Z,U).
\]

Therefore throughout the positive quadrant,

\[
\frac{S_2(z,u)S_5(z,u)}{(z^a+1)(u^e+1)}
=\frac{2}
{(1+z^{-a})(1+u^{-e})
\prod_{p\in P}(1+1/P_p(z,u))}.                     \tag{R}
\]

At `(2,5)` the right side is 1. If `z≥2,u≥5` and at least one inequality is strict, one of the first two denominator factors strictly decreases, and none of the other positive factors increases. The right side is therefore strictly larger than 1. Both source equations cannot hold there simultaneously.

This directly proves uniqueness of the joint point in the upper quadrant for any exact (E). It does **not** prove the full-quadrant Jacobian sign or the quantitative determinant bound; those are the additional content supplied by the uniform derivative estimates in the H2 range. The author was notified of this distinction before this review was saved.

## 6. Scope

The proof supplies two uniform derivative-excess bounds and a nonsingular, quantitatively controlled intersection for the two exact source functions. It does not supply a uniform bound on either polynomial's degree, or a finiteness theorem for the collection of moving source polynomials. The final statement that the exponent-bound problem remains open is justified.

This review is an independent paper calculation. It neither claims new Lean acceptance nor treats finite arithmetic tests as the proof of the universal statements.
