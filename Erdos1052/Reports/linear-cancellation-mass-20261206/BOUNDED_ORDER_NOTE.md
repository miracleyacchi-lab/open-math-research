# A source-mass bound for vertices of bounded multiplicative order

2026-12-06 JST. **Independent mathematical note. Not a claim of literature priority or a solution of H2. No Lean kernel verification.**

This is a separate extension of the marked-residue argument for `m | 2p+1`. The main linear-residue report need not depend on this note. All inequalities used below are proved here by elementary algebra, a resultant identity, and a finite-forest telescoping argument.

## 1. Setting and statement

Let S be a finite forest whose distinct labels are odd primes p. Its ordinary children satisfy

\[
p+1=M_p\prod_{q\in\operatorname{Ch}(p)}q,\qquad M_p\in\mathbb Z,\quad M_p\ge2.
\tag{1}
\]

Every non-root has exactly one parent. The source forests of exact E satisfy these conditions, with `M_p` a product of powers of 2 and 5. Define the product of the true roots by

\[
R_0=\prod_{p\text{ a root of }S}p.
\]

For integers `d≥2` and `m≥2`, put

\[
f_d(Z)=(Z+1)^d-Z^d,\quad D=d-1,\quad C_d=d^2(d+2),
\]
\[
T_d(m)=\{p\in S:m\mid f_d(p)\},\qquad
\rho_d(m)=\frac{m^{1/D^2}}{2C_d}.
\]

The divisibility condition automatically implies `gcd(p(p+1),m)=1`. Thus, in the finite unit group modulo m, it is exactly

\[
\left(\frac{p+1}{p}\right)^d\equiv1\pmod m.
\]

There is no assumption that m is prime, squarefree, or coprime to d.

**Theorem.** If `ρ_d(m)>1`, then

\[
\boxed{\quad |T_d(m)|\log\rho_d(m)\le2\log R_0.\quad}
\tag{2}
\]

The inequality is strict when `T_d(m)` is nonempty. In particular, if

\[
m\ge(2C_d)^{2D^2},
\]

then

\[
\boxed{\quad |T_d(m)|\le\frac{4D^2\log R_0}{\log m}.\quad}
\tag{3}
\]

Again, the last inequality can be made strict when the marked set is nonempty.

For a true source forest with source `βⁿ+1`, the true root product divides that source, so

\[
\log R_0\le\log(\beta^n+1)<n\log\beta+\log2.
\tag{4}
\]

Consequently, for fixed `d≥2` and `δ>0`, moduli `m≥β^{δn}` give a uniform bound on the number of marked vertices once n is large enough for the explicit modulus threshold. For example, for integer n≥1 and β∈{2,5}, the bound

\[
|T_d(m)|<\frac{8(d-1)^2}{\delta}
\tag{5}
\]

holds whenever the preceding threshold is met. The more precise expression from (3)–(4) is

\[
|T_d(m)|<\frac{4(d-1)^2}{\delta}
\left(1+\frac{\log2}{n\log\beta}\right).
\]

For d=2, `f₂(p)=2p+1`. The specialized linear-residue argument has a sharper constant and no large artificial threshold; this general result is not presented as an improvement of that special case.

## 2. Two elementary forest facts

### 2.1 Frontier products decrease

Replacing a label p in a frontier by all its ordinary children changes its factor p to

\[
\prod_{q\in\operatorname{Ch}(p)}q=\frac{p+1}{M_p}\le\frac{p+1}{2}<p.
\]

Dropping a branch with no selected descendant also decreases the product. Therefore the product of any descendant antichain below p is at most p. Across all true roots, the product of any antichain is at most `R₀`.

### 2.2 An ancestor path has an affine form

Along any path, each row has the form

\[
p_i=A_i p_{i+1}-1,\qquad A_i\ge2,
\]

where `A_i` includes the smooth multiplier and the labels of side children. Composing one or more rows yields

\[
p=Aq-B,\qquad A\ge2,\qquad1\le B\le A-1.
\tag{6}
\]

For induction, if `q=A'q'−B'`, then `Aq−B=AA'q'−(AB'+B)`; the new positive intercept is at most `A(A'−1)+(A−1)=AA'−1`.

## 3. A fixed polynomial whose roots all have real part −1/2

The polynomial `f_d` has degree D and leading coefficient d. Its D roots are

\[
\alpha_j=\frac1{\zeta_j-1},
\]

where `ζ_j` runs over the nontrivial d-th roots of unity. Since `|ζ_j|=1`, a direct calculation gives

\[
\Re\alpha_j=-\frac12.
\tag{7}
\]

Furthermore,

\[
|\alpha_j|\le\frac1{2\sin(\pi/d)}\le\frac d4.
\tag{8}
\]

The last inequality follows from `sin x≥2x/π` on `[0,π/2]`, applied to `x=π/d`. This elementary sine inequality follows, for example, from concavity on that interval.

For every complex z,

\[
f_d(z)=\sum_{i=0}^{d-1}(z+1)^{d-1-i}z^i,
\]

so

\[
|f_d(z)|\le d(|z|+1)^D.
\tag{9}
\]

## 4. A repeated bounded-order mark forces a large path multiplier

Suppose two marked vertices p,q have the ancestor relation (6). Because m divides both `f_d(q)` and `f_d(Aq−B)`, it divides the integer resultant

\[
\mathcal R=\operatorname{Res}_Z(f_d(Z),f_d(AZ-B)).
\tag{10}
\]

For completeness, this divisibility does not require any leading coefficient to be invertible modulo m. The integer Sylvester matrix and its adjugate produce integer polynomials U,V with `Uf_d+V f_d(AZ−B)=±𝓡`. Evaluating at q proves `m|𝓡`.

The resultant is nonzero. If α were a common root after substitution, (7) would give

\[
\Re(A\alpha-B)=-\frac A2-B<-\frac12,
\]

whereas every root of `f_d` has real part exactly `−1/2`. Hence the polynomials have no common complex root.

Use the pairwise-root product formula for the resultant. For any two roots α_i,α_j, (8) and `B≤A−1` give the safe bound

\[
|A\alpha_i-B-\alpha_j|
\le\frac{Ad}{4}+(A-1)+\frac d4
\le A\left(\frac d2+1\right)
\le A(d+2).
\]

The last two inequalities hold for every `A≥2,d≥2`; no comparison of d with A is needed. Therefore

\[
|\mathcal R|
=d^{2D}\prod_{i=1}^{D}\prod_{j=1}^{D}|A\alpha_i-B-\alpha_j|
\le d^{2D}[A(d+2)]^{D^2}
\le(C_d A)^{D^2}.
\]

The final step uses `D≥1`, so `d^{2D}≤d^{2D²}`. This pairwise-root estimate is deliberately coarse and leaves the explicit constant `C_d=d²(d+2)` unchanged.

Combining nonvanishing with `m|𝓡` gives

\[
\boxed{\quad A\ge\frac{m^{1/D^2}}{C_d}.\quad}
\tag{11}
\]

Since `q≥3` and `B≤A−1`,

\[
\frac pq=A-\frac Bq\ge A-\frac{A-1}{3}>\frac{2A}{3}
\ge\frac{2m^{1/D^2}}{3C_d}>\rho_d(m).
\tag{12}
\]

This argument applies to a path of arbitrary length and arbitrary side branches. It uses actual integer affine multipliers, not a bound on path length or on smooth multipliers.

## 5. Every marked leaf has a large label

For any marked p, the positive integer `f_d(p)` is a nonzero multiple of m. Since `p≥3`, (9) gives

\[
m\le f_d(p)\le d(p+1)^D\le d(4p/3)^D.
\]

Therefore

\[
p\ge\frac34(m/d)^{1/D}>\rho_d(m).
\tag{13}
\]

To verify the last strict inequality, divide its lower bound by `ρ_d(m)`. The ratio is

\[
\frac{3C_d}{2d^{1/D}}\,m^{1/D-1/D^2}>1,
\]

because the exponent of m is nonnegative, `d^{1/D}≤d`, and `C_d=d²(d+2)`. In particular (13) applies to the leaves of the compressed marked forest; they need not be leaves of the original forest.

## 6. Telescoping on the compressed marked forest

Assume the marked set is nonempty. Join each marked vertex to its nearest marked ancestor, if one exists. Let

- ℓ be the number of leaves of this compressed forest;
- u be the number of vertices with exactly one compressed child;
- b be the number with at least two compressed children;
- r be the number of compressed roots;
- `k=|T_d(m)|=ℓ+u+b`.

Counting edges gives `b≤ℓ−r`, so

\[
k\le2\ell+u-r\le2(\ell+u)-r.
\tag{14}
\]

Let `R_T` be the product of the compressed roots. They form an antichain, hence `R_T≤R₀` by Section 2.1. The exact logarithmic telescope is

\[
\log R_T
=\sum_{p\text{ compressed leaf}}\log p
+\sum_{p\text{ compressed internal}}
\left(\log p-\sum_{q\text{ compressed child of }p}\log q\right).
\]

For a branching vertex the bracket is nonnegative by the frontier-product fact. For a unary vertex it is strictly larger than `log ρ_d(m)` by (12). A compressed leaf contributes strictly more than `log ρ_d(m)` by (13). Thus

\[
\log R_0\ge\log R_T>(\ell+u)\log\rho_d(m)
>\frac k2\log\rho_d(m),
\]

where positivity of `log ρ_d(m)` and `r≥1` in (14) justify the last step. This proves (2) for nonempty marks. If the marked set is empty, the weak inequality is immediate, including an empty source forest.

Finally, if `m≥(2C_d)^{2D²}`, then

\[
\log\rho_d(m)=\frac{\log m}{D^2}-\log(2C_d)
\ge\frac{\log m}{2D^2},
\]

which proves (3).

## 7. A precise cut-count corollary

In a fixed complete source forest, an ancestor-closed cut A is determined by the root set of its complement: the complement is the union of the complete descendant trees from those roots.

Consequently, a family of cuts whose **entire available frontier** is contained in `T_d(m)` has cardinality at most

\[
2^{|T_d(m)|}.
\]

At a modulus `m≥β^{δn}` with fixed d,δ, this number is bounded independently of n once the explicit threshold holds.

This is only a corollary for a family satisfying the stated frontier condition. The theorem does not say that all cuts satisfy it. For cancellation cubes, the separate half-density rigidity result gives d=2 when cube dimension is at least 3. No classification of other cancellation densities or a bounded d for all remaining states is claimed here.

## 8. Scope, relation to prior work, and open points

The argument needs neither a cap on transfer X nor a cap on branching, depth, absolute residuals, or reduced ratio heights. Its genuine output is a count of **actual vertices** satisfying one fixed-degree congruence. It does not charge prime factors of residual differences to the ordinary supply budgets.

The main linear-residue result is sharper at d=2. This note records an extension to fixed d. The proof methods are elementary affine composition, a standard resultant identity proved through the Sylvester adjugate, and compressed-forest mass accounting. Literature priority and whether a fully general fixed-degree version already exists elsewhere in the research archive have **not** been established. Earlier aggregate-affine, order-affine-dispersion, and polynomial-template methods should be cited as methodological predecessors when the note is integrated.

The dependence on d is material. This is not a uniform estimate as d grows arbitrarily with n. It also does not prove that some cut has small reduced height, that either weak source budget is deficient for every sufficiently large admissible exponent pair, or that H2/Erdős #1052 is finite. No finite computation is used as proof of these quantified bounds, and no Lean kernel acceptance is asserted.
