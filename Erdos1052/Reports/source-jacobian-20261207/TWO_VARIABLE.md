# Both hub variables: a second uniform derivative bound and transverse source intersection

2026-12-07 JST. This is an elementary continuation of the true-row derivative proof in `SOURCE_LIFT.md`. It uses both exact source equations. It proves no upper bound on the exponents.

## 1. Definitions and domain

For a finite complete ordinary prime forest with unique ordinary supply, write

\[
p+1=2^{h_p}5^{w_p}\prod_{q\in C(p)}q,
\qquad h_p\ge1,\quad w_p\ge0,
\]

where ordinary primes exclude 2 and 5. Define

\[
P_p(Z,U)=Z^{h_p}U^{w_p}\prod_{q\in C(p)}P_q(Z,U)-1.
\]

Then `P_p(2,5)=p`. The degree in `Z` is the sum `H(T_p)` of all binary row exponents in the subtree; the degree in `U` is its total five-charge `W(T_p)`. Their leading coefficients need not coincide: after setting `Z=2`, a pure subtree is a positive prime constant.

For a forest `F`, let `A_F(Z,U)` be the product over its roots and let `H_F,W_F` be the two total row charges. On the real quadrant `z≥2,u≥5`, all its vertex polynomials are positive. Put

\[
\epsilon_{F,Z}(z,u)=z\partial_z\log A_F(z,u)-H_F,
\qquad
\epsilon_{F,U}(z,u)=u\partial_u\log A_F(z,u)-W_F.
\]

If `B_v(z,u)=∏_{t on the ancestor path of v}(1+1/P_t(z,u))`, exact differentiation gives

\[
\epsilon_{F,Z}=\sum_{v\in F}h_v(B_v-1),\qquad
\epsilon_{F,U}=\sum_{v\in F}w_v(B_v-1).             \tag{1}
\]

Both are nonnegative. The first is positive for every nonempty forest, and the second is positive exactly when `W_F>0`. Since all vertex polynomials are nondecreasing in either variable in this quadrant, each excess is no larger there than its value at `(2,5)`.

The preceding source-lift proof establishes

\[
0\le\epsilon_{F,Z}(2,5)<197/24.                    \tag{2}
\]

This manuscript proves the companion bound

\[
\boxed{0\le\epsilon_{F,U}(2,5)<65/48.}              \tag{3}
\]

Neither constant depends on the number of vertices, the depth, either degree, or either total charge.

## 2. Proof of the five-variable bound

At `(2,5)`, the ancestor product in (1) satisfies

\[
B_v(2,5)<\frac{v+1}{v-1}.
\]

This follows from `p_parent≥2p_child−1` and the telescoping product along the smallest permitted increasing path. If `W_F>0`, (1) gives

\[
0<\epsilon_{F,U}(2,5)<2\sum_{v\in F}\frac{w_v}{v-1}.\tag{4}
\]

For `W_F=0` both quantities in (4) are zero instead; (3) still holds.

Choose one child at every nonleaf, partitioning the forest into disjoint paths beginning at distinct actual leaves. Along one path `p_0=ℓ,p_1,…,p_k`, the true row gives

\[
p_i+1\ge2\cdot5^{w_i}p_{i-1},\qquad
p_i-1\ge5^{w_i}(p_{i-1}-1).
\]

For every integer `w≥0`, `w≤(5^w−1)/4`. Consequently,

\[
\frac{w_i}{p_i-1}
\le\frac14\left(\frac1{p_{i-1}-1}-\frac1{p_i-1}\right).
\]

This remains true for `w_i=0`. After summing the path including its leaf,

\[
\sum_{i=0}^k\frac{w_i}{p_i-1}
\le\frac{w_\ell+1/4}{\ell-1}-\frac1{4(p_k-1)}
<\frac{w_\ell+1/4}{\ell-1}.                        \tag{5}
\]

Distinct actual leaves have distinct pairs `ℓ+1=2^h5^w`. Pure leaves require `h≥2`; charged leaves have `h,w≥1`. Enlarge to the entire grid, including composite labels. For pure pairs,

\[
\sum_{h\ge2}\frac{1/4}{2^h-2}
\le\frac18+\frac13\sum_{h\ge3}2^{-h}
=\frac5{24}.
\]

For charged pairs, use `2^h5^w−2≥(4/5)2^h5^w`:

\[
\begin{aligned}
\sum_{h,w\ge1}\frac{w+1/4}{2^h5^w-2}
&\le\frac54\left(\sum_{h\ge1}2^{-h}\right)
\left(\sum_{w\ge1}(w+1/4)5^{-w}\right)\\
&=\frac54\left(\frac5{16}+\frac1{16}\right)
=\frac{15}{32}.
\end{aligned}
\]

Together (4)–(5) give

\[
\epsilon_{F,U}(2,5)
<2\left(\frac5{24}+\frac{15}{32}\right)=\frac{65}{48}.
\]

The empty forest and forests with zero five-charge have excess zero and are included separately. No finite leaf cutoff is used.

## 3. Two exact source functions

Now assume the true balance

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p.                        \tag{E}
\]

Let `D_2,D_5` be its disjoint complete source forests, and set

\[
c=v_5(2^a+1),\quad X=c+W(D_2),\quad Y=H(D_5).
\]

The exact budgets are `H(D_2)=a−Y`, `W(D_5)=e−X`. Define the genuine two-variable source lifts

\[
S_2(Z,U)=U^c A_{D_2}(Z,U),\qquad
S_5(Z,U)=2A_{D_5}(Z,U).
\]

Their values at `(2,5)` are `2^a+1` and `5^e+1`. On the positive quadrant define logarithmic ratios

\[
f(z,u)=\log\frac{S_2(z,u)}{z^a+1},\qquad
g(z,u)=\log\frac{S_5(z,u)}{u^e+1}.
\]

Both vanish at `(2,5)`. These equalities at one point are not polynomial identities.

For the literal H2 range `e≥41`, `8∤e`, the mandatory five-source trees and abundance budgets imply `X≥4`, `Y≥9`. The proof, including all three allowed dyadic classes of `e`, is reproduced in `SOURCE_LIFT.md` §5 and inherited from `charge-two-20261204/PROOF.md` §1. No stronger odd-e-only hypothesis is substituted.

## 4. Jacobian sign throughout the upper quadrant

Use logarithmic coordinates `s=log z,t=log u`. Abbreviate the four forest excesses by `z_2,z_5,u_2,u_5` and put

\[
\delta_a=\frac{a}{z^a+1},\qquad
\delta_e=\frac{e}{u^e+1}.
\]

Exact differentiation gives

\[
J=\frac{\partial(f,g)}{\partial(s,t)}
=\begin{pmatrix}
-Y+z_2+\delta_a & X+u_2\\
Y+z_5 & -X+u_5+\delta_e
\end{pmatrix}.                                   \tag{6}
\]

The `U^c` factor contributes exactly `c` to the second entry and no excess. This is why that entry contains the same `X` as the five-source degree deficit.

For `z≥2,u≥5`, `δ_a≤1/2`, `δ_e≤1/5`. The monotonicity following (1) gives `z_i<197/24` and `u_i<65/48`. Hence

\[
f_s<-9+197/24+1/2=-7/24<0,
\]

\[
g_t<-4+65/48+1/5=-587/240<0,                        \tag{7}
\]

whereas `f_t=X+u_2>0` and `g_s=Y+z_5>0`.

More precisely, `0<−f_s<Y` and `0<−g_t<X`, since the correction terms are positive. Thus

\[
f_sg_t<XY\le f_tg_s,
\qquad\boxed{\det J<0}.                            \tag{8}
\]

The two actual source equations meet transversely at `(2,5)`: their gradients are linearly independent. This statement is about the fixed polynomials of any hypothetical H2 solution and uses their genuine rows and both source budgets.

There is a quantitative version at the original point. Put `A=z_2+δ_a`, `B=u_5+δ_e`. Rearranging the determinant gives

\[
\det J=-X(z_2+z_5+\delta_a)
-(Y-A)(u_2+u_5+\delta_e)-u_2(z_5+A).
\]

All the latter subtracted terms are nonnegative and the middle one is strictly positive. From the binary-variable integral estimate,

\[
\log\prod_{p\in P}(1+1/p)
=\int_2^\infty\epsilon_{P,Z}(r,5)\frac{dr}{r}
\le\epsilon_{P,Z}(2,5)=z_2+z_5.
\]

Therefore at `(2,5)`,

\[
\boxed{\det J<-X\log\frac{2}{(1+2^{-a})(1+5^{-e})}<0.}\tag{9}
\]

The ordinary forest is nonempty in the H2 range, so its abundance is strictly larger than one. No limiting passage is needed for (9).

## 5. Joint source intersection: an elementary consequence on every exact-E branch

For a fixed pair of genuine source polynomials, `(2,5)` is the unique simultaneous source intersection in the upper quadrant. In fact this conclusion does **not** require the H2 lower bounds or the new derivative estimates. The independent review gives the following direct proof, which is the appropriately stronger formulation.

Multiplying the complete rows yields the polynomial identity

\[
S_2(Z,U)S_5(Z,U)\prod_{p\in P}(P_p(Z,U)+1)
=2U^eZ^a\prod_{p\in P}P_p(Z,U).
\]

Consequently, throughout the positive quadrant under consideration,

\[
\frac{S_2(z,u)S_5(z,u)}{(z^a+1)(u^e+1)}
=\frac{2}{(1+z^{-a})(1+u^{-e})
\prod_{p\in P}(1+1/P_p(z,u))}.                     \tag{10}
\]

At `(2,5)` the ratio is 1. Every factor in the denominator is nonincreasing as either coordinate increases, and `1+z^{-a}` or `1+u^{-e}` strictly decreases whenever its own coordinate increases. Thus the ratio is strictly greater than 1 at every other point of `[2,∞)×[5,∞)`. Both source equations cannot hold at such a point. This works for every exact (E) with positive `a,e`.

The new Jacobian estimates give a finer description in the H2 range. For each `z≥2`, the equation `f(z,u)=0` has a unique solution `u=U(z)≥5`: at `u=5` its value is nonpositive, `f_t>0`, and its degree `X≥4` in `u` gives `f(z,u)→∞` as `u→∞`. The implicit curve satisfies

\[
0<\frac{d\log U}{d\log z}=-\frac{f_s}{f_t}<\frac YX,
\qquad
\frac{d}{d\log z}g(z,U(z))=-\frac{\det J}{f_t}>0.     \tag{11}
\]

Uniqueness of the joint point is therefore not counted as an independent consequence that requires the new constant bounds. The uniform Jacobian sign, its quantitative estimate, and the bounds on the source-curve slopes are the additional differential statements.

## 6. Relation to the missing exponent bound

The uniform excess bounds, a nonsingular Jacobian, and uniqueness for a fixed pair of polynomials do not bound their degrees or their integer coefficients. As the forest varies, so do the two source polynomials. The unique joint point therefore does not make the collection of all possible forests finite, and no uniform finiteness theorem with the required moving-polynomial hypotheses has been supplied.

The result prevents silently manufacturing higher-order contact or an additional real solution by combining the two source equations. It gives a rigorous constraint on any actual H2 solution. The remaining task is still to exclude unbounded genuine forest/source data or bound `a` directly. No original H2 solution, counterexample, or Lean kernel verification is claimed.
