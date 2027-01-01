# Two binary factors, two genuinely varying widths: all ranks on divisible gap families

Status: unconditional mathematical proof over algebraically closed characteristic zero; Lean not yet implemented. The exact modular replay checks finitely many specializations and is not the proof. The separate gap-two theorem handles all b≥2, without divisibility.

## Theorem and notation

For all integers k≥2 and b≥k(k−1) with k(k−1) dividing b, the Segre variety of vector-space format (2,2,b,b+k) has
\[
 \dim \sigma_r=\min\{r(2b+k+1),4b(b+k)\}-1
 \quad(r\ge 1).
\]
Thus k can grow along with b; this is not an exact rational-ratio family. Write c=b+k, N=4bc, S=2b+k+1. The critical upper rank \(r_+=2b+k-1\) satisfies \(r_+ S-N=k^2-1\), with \(0<k^2-1<S\). The adjacent lower rank is \(r_-=r_+-1\). It suffices to prove full row rank of the tangent sum at r_+ and independence of r_- full affine tangents. Terracini and the genericity of a nonzero minor then give the dimension formula at all ranks. The case k=2 is covered by the separate gap-two proof; the arguments below prove the upper rank for k≥2 and the lower rank for k≥3.

We work over an algebraically closed field K of characteristic zero. Let D,A,B,C be the factors; D has basis e_L,e_R, A has dimension two, B has basis e_i (1≤i≤b), and C=U⊕H with U basis f_i and H of dimension k, basis g_0,…,g_{k-1}. Put W=A⊗B. Nonzero rational parameters ε and (for the lower rank) T_l will be chosen near zero with \(0<\varepsilon<1\) and \(T_l=-l\varepsilon\).

## Split tangent framework for both ranks

Take b left points e_L⊗u_i⊗f_i, with u_i=(1,εt_i)⊗e_i and t_i=i. The right points, at the central specialization τ=0, have the form e_R⊗q_j⊗w_j.
There are b ordinary right points with q_i=(1,t_i)⊗e_i, w_i=f_i+h_i, \(h_i=g_0+d_{G(i)}\). Here G(i) labels the group containing i, and the group vectors d_J will be fixed below with no g_0 component. The extra stars have \(q_{*l}=(1,T_l)\otimes\sum_i v_l(G(i)) e_i\) and \(w_{*l}=h_{*l}\in H\). Deform each right ordinary D-coordinate to \(e_R+\tau\lambda_{G(i)}e_L\), \(\lambda_J=J\), while the right stars and left points remain fixed. Put \(P_0=\langle q_j\rangle\subseteq W\), \(W_0=\langle w_j\rangle\subseteq C\) (ordinary and star indices). All t_i and all εt_i are pairwise distinct; all T_l differ from t_i.

At τ=0 the tangent span splits by e_L/e_R. In the right block the span of right core tangents is \(P_0\otimes C+W\otimes W_0\): the C-axis replacements supply \(P_0\otimes C\); \(T_{q_j}+P_0=W\) for every j. Indeed \(T_{q_i}\) contains the entire e_i row and all other rows of slope t_i, and q_h supplies slope t_h≠t_i on row h≠i. At a star, its B-axis replacements supply slope T_l on every row, and q_h supplies slope t_h≠T_l. The quotient of the right block by these columns is \((W/P_0)\otimes(C/W_0)\). The external left D-axis columns project there as \(u_i\otimes f_i\).

For the left block, the b left core tangents force any conormal form \(F(x,e_i,z)\) to vanish when z∈U. Each off-diagonal cell (e_i,f_j) has both slopes εt_i and εt_j imposed by C and B tangents, and on the diagonal both A directions are imposed; thus
\[
F(x,e_i,z)=\det((1,\varepsilon t_i),x)\,\alpha_i(z_H),\qquad \alpha_i\in H^* .
\]
The right ordinary D-axis columns impose exactly \(\alpha_i(h_i)=0\) for each i, since \((1-\varepsilon)t_i\ne0\). If \(z=z_0g_0+z'\), \(z'\in\langle g_1,\ldots,g_{k-1}\rangle\), write
\[
 \alpha_i(z)=t_i^{-1}\beta_i(z'-z_0 d_{G(i)})
\]
for arbitrary covectors β_i on that (k−1)-space, subject only to the stars' radial conditions. The lth radial condition is
\[
 \sum_i v_l(G(i))(T_l/t_i-\varepsilon)\,\beta_i(h_{*l})=0
 \tag{1}
\]
where our h_*l have no g_0 component.

For each ordinary j in group J and each star l form
\[
 v_j^l=q_{*l}+\sum_{i\ne j}
 \frac{(t_j-T_l)v_l(G(i))}{t_i-t_j}q_i .
\]
It belongs to \(T_{q_j}\): on row i≠j its projection modulo K(1,t_j) is zero, and row j is unrestricted. If \(v=\sum_h k_h q_h\in T_{q_j}\), the expression represented by the core tangent \(v\otimes w_j\) at right j minus \(\sum_h k_h\) of the C-axis replacements \(q_h\otimes w_j\) at right h is a relation at τ=0. Under J'(0) its left block image is \(\sum_h (\lambda_j-\lambda_h)k_h q_h\otimes w_j\), writing \(\lambda_{*l}=0\). One may use all single-factor replacement columns to compute derivatives. For lower-rank injectivity use bases for each tangent space: choose the C-replacements, a basis for \(T_{q_j}/Kq_j\) represented by A/B replacements, and one D-axis direction; the radial reduction keeps these formulas unchanged since the own-point radial cancels.

In both applications the relevant ordinary derivative pairing on β has, at the limiting parameters ε=T_l=0, the form
\[
 t_j\sum_{G\ne J}v_l(G)(\lambda_J-\lambda_G)
 \sum_{i\in G}\frac{\beta_i(d_J-d_G)}{t_i-t_j}.
 \tag{2}
\]
The formula is used at zero only to prove a matrix minor is a nonzero rational function of the parameters. It follows by expanding the preceding expression: for ordinary right i the determinant contributes \((1-\varepsilon)t_i\); for star l it contributes \(T_l-\varepsilon t_i\), whose scaled expression vanishes in this limit. All coefficients after using the β_i normalization are polynomial in ε,T_l with fixed nonzero denominators t_i and t_i−t_j (for the ordinary relations).

We use (2) when the number of groups m equals one plus the number of stars, all groups have the same size n, and the m group points d_G are an affine basis of an (m−1)-dimensional vector space. Suppose \(V=(v_l(G))\) has every deletion-of-one-group minor nonzero. For each j∈J vary l and invert the restriction of V to groups other than J. This splits (2) into pairs of distinct groups, after dividing by nonzero \(t_j(\lambda_J-\lambda_G)\). For fixed source G and target J, the matrix \((1/(t_i-t_j))_{j\in J,i\in G}\) is nonsingular: a partial fraction sum with these n simple poles has numerator of degree at most n−1; vanishing at the n target nodes makes those residues all zero. For fixed G, the \(d_J-d_G\), J≠G, are a basis, so the ordinary derivative rows pair invertibly with all β_i components on the group vector space. At nonzero sufficiently small rational ε, with \(T_l=0\) or \(T_l=-l\varepsilon\) as specified below, that restricted matrix remains invertible.

## Upper rank: m=k groups, y=k−1 stars

It suffices here that k divides b. Take k equal groups, \(d_G=g_G\) for G<k and \(d_k=0\). Take y=k−1 stars, \(h_{*l}=g_l\), T_l=0; take v_l to be the group vectors e_l−e_k (group coordinates), l=1,…,k−1. Then every deletion minor is nonzero. The \(q_j\) and \(w_j\) are separately linearly independent: modulo the ordinary q_i, each star projects to \(-t_i v_l(G(i))\) in the slope-complement row i, preserving the independence of v_l; modulo the f_i projections of ordinary w_i, the stars have independent h_*l. Thus \(C/W_0\) is one-dimensional. The images of u_i span \(W/P_0\), since \(u_i\equiv (1-\varepsilon)(-t_i)(0,1)\otimes e_i\pmod{\langle q_i\rangle}\). Every f_i projects to the same nonzero class −g_0, so the right block is full. The left conormal is a subspace of the β covectors above. The invertibility of (2) at small nonzero ε already detects all of those covectors, hence in particular the ones satisfying (1). Consequently the first derivative map \(\ker J(0)\to\mathrm{coker}\,J(0)\) is surjective. This gives full row rank at generic τ.

## Lower rank: m=k−1 groups, y=k−2 stars

It suffices here that k−1 divides b and the common group size n is at least k. We have k≥3, y≥1. Set \(\rho_G=G\) for G≤y and \(\rho_m=0\); use \(v_l(G)=\rho_G^{l-1}\), 1≤l≤y (constant 1 when l=1, including at zero), so every group deletion minor is Vandermonde. Put \(d_G=g_G\) for G≤y and \(d_m=0\). Use \(h_{*l}=g_l+\rho_l g_{y+1}\) and \(T_l=-l\varepsilon\). The star vectors h_*l are independent. The q_j are also independent: modulo ordinary q_i, the stars have coordinates \((T_l-t_i)v_l(G(i))\); a relation vanishing on the ≥2 t_i values in each group forces the coefficient of t_i to vanish in every group, then Vandermonde independence forces all relation coefficients zero. The w_j are independent by the same f_i/H projection as in the upper rank.

**Right exterior columns are independent modulo right core.** Let V be the b×y matrix with row i and column l equal to \(v_l(G(i))\). Modulo the ordinary q_i in W the right stars generate the subspace \(M=\langle((T_l-t_i)v_l(G(i)))_i\rangle\subset K^b\). In \(C/W_0\), the classes of (g_0,g_{y+1}) form a basis, because \(C/W_0\simeq H/\langle h_{*l}\rangle\); \(f_i\equiv-h_i\equiv -g_0+\rho_{G(i)}g_{y+1}\). The image of u_i is a nonzero scalar multiple of the class of coordinate i in \(K^b/M\). Independence of the resulting b right-exterior columns thus amounts to \(x\in M,\ \rho x\in M\) implying x=0, where \((\rho x)_i=\rho_{G(i)}x_i\). Write \(x_i=\sum_l a_l(T_l-t_i)v_l(G(i))\), \(\rho_{G(i)} x_i=\sum_l b_l(T_l-t_i)v_l(G(i))\). Comparing coefficients and constants of t_i on the ≥2 points per group shows
\[
 \rho\sum_l a_l\rho^{l-1}=\sum_l b_l\rho^{l-1},\qquad
 \rho\sum_l T_l a_l\rho^{l-1}=\sum_l T_l b_l\rho^{l-1}
\]
at the m=y+1 distinct group values of ρ. Both polynomial differences have degree at most y, so these are polynomial identities. The first gives \(a_y=0,b_1=0,b_{l+1}=a_l\); the second gives \((T_l-T_{l+1})a_l=0\) for l<y. All a_l vanish since the T_l are distinct. This proves the right exterior independence.

**Kernel relations of right core.** At each q_j, \(T_{q_j}\cap P_0\) has dimension y+1 because \(T_{q_j}+P_0=W\), \(\dim T_{q_j}=b+1\), and \(\dim P_0=b+y\). Choosing a complement to Kq_j in T_{q_j} gives exactly y relations per right point: the C columns are independent for the b+y independent q_j, and modulo \(P_0\otimes C\) the other columns split according to the independent w_j. Their only relations are precisely these y choices at each j. At ordinary points the \(v_j^l\) above are independent modulo Kq_j, by their distinct star coefficients. At star j=*l use the y−1 vectors
\[
 q_{*h}-\sum_i \frac{(T_h-T_l)v_h(G(i))}{t_i-T_l}\,q_i
 \quad(h\ne l),
\]
and the one vector \(\sum_i v_l(G(i))/(t_i-T_l)\,q_i\). The first vectors project modulo the slope T_l to zero on every row; the last projects (in the complementary slope coordinate) to v_l, as allowed by the A-axis tangent. These y vectors are independent modulo \(Kq_{*l}\): the fresh star coefficients distinguish the first y−1 and the last is nonzero with only ordinary coefficients. They give the right-core kernel basis.

**Left exterior columns and all kernel derivatives.** Write β_i in components on \(\langle g_1,\ldots,g_y\rangle\) and an extra coordinate \(\xi_i=\beta_i(g_{y+1})\). At small ε the ordinary derivative rows are invertible on the b y base components by (2). They have exactly zero ξ coefficients, since w_j for ordinary j has h_j∈⟨g_0,…,g_y⟩ and \(\alpha_i(h_j)=t_i^{-1}\beta_i(d_J-d_G)\).

The extra-coordinate coefficient of (1) for star l, after dividing by \(\rho_l\ne0\), is \(v_l(G(i))(T_l/t_i-\varepsilon)\). For a star relation at *l, the derivative uses only ordinary q_i contributions because all stars have λ=0. On ξ, its coefficients after dividing by a nonzero constant are \(\lambda_{G(i)}v_h(G(i))/(t_i-T_l)\) for h≠l, and the same with h=l from the final vector. Indeed \(w_{*l}=g_l+\rho_l g_{y+1}\) and the ordinary determinant supplies \((1-\varepsilon)t_i\) cancelling the \(t_i^{-1}\) from α_i; \(T_h-T_l\ne0\) for h≠l.

These y+y² linear forms on the ξ_i (all star radials and all star kernel derivatives) are independent. A linear dependence would give, for each group G and each t=t_i in its n-point set, the identity
\[
 \sum_l A_l v_l(G)(T_l/t-\varepsilon)
 +\lambda_G\sum_{l,h}B_{lh}\frac{v_h(G)}{t-T_l}=0.
\]
Multiplication by \(t\prod_l(t-T_l)\) gives a polynomial of degree at most y+1. There are n≥k=y+2 distinct roots, none a pole, in each group; the rational function is therefore identically zero on each group. The coefficient of the simple pole at T_l gives \(\lambda_G\sum_h B_{lh}v_h(G)=0\); since \(\lambda_G\ne0\) for every group and the v_h are independent over the group set, every B_lh vanishes. The remaining constant term at infinity yields \(-\varepsilon\sum_l A_l v_l(G)=0\) for every G, so all A_l vanish.

It follows first that left exterior columns are independent modulo left core. Indeed the left core has independent tangents: its central conormal, before right radial conditions, has dimension bk, giving core span \(2bc-bk=b(b+c)\), the sum of the b core tangent dimensions. The b ordinary right radials yield one independent condition on α_i for each i; the y star radials remain independent on the resulting β parameter space, by their just-proved ξ projections. The total kernel at τ=0 therefore consists solely of the right-core kernel, by the right-exterior independence proved above.

On the left conormal (satisfying the star radial conditions), the y b+y² right-core kernel derivative rows are linearly independent: before restricting to the conormal, the ordinary derivative rows are independent and have no ξ coefficients; the star derivative rows together with the star radial conditions are independent on ξ. Therefore no combination of the derivative rows vanishes on the conormal, since it would have to be in the span of the star radial rows. This proves that the first derivative map from \(\ker J(0)\) into the full cokernel is injective (already its left block projections detect all relation vectors). Consequently the entire tangent matrix, using one basis for each tangent, has full column rank at generic τ.

## Matrix lifting and scope

For completeness, the first-order lifting lemma used in both directions is: if \(J(\tau)\) is polynomial and \(J'(0):\ker J(0)\to\mathrm{coker}\,J(0)\) has rank s after passing to the quotient, then \(\operatorname{rank}_{K(\tau)}J\ge \operatorname{rank}J(0)+s\). Put \(J(0)\) in constant pivot bases with an identity block; choose an s×s minor in the lower-right first derivative block, adjoin the original pivots, and use the nonzero leading coefficient of order s (or take the Schur complement over K[[τ]]). Surjectivity gives full row rank; injectivity gives full column rank. The upper proof can use a redundant matrix of tangent replacements. The lower proof chooses a basis of the full tangent space at each point as stated; its cardinality is S at all τ.

For k≥3, b divisible by k(k−1) gives all assumptions for both neighboring ranks, with n=b/(k−1)≥k in the lower proof. For k=2 all widths are covered by the separate gap-two proof. This goes beyond exact rational rays, but does not cover arbitrary (b,k) or more than two binary factors, nor does it imply the full AOP conjecture. Changed T_l=0 is not allowed in the lower proof; zero is used only as a limit in the ordinary derivative minor. all displayed coordinates are rational for rational parameters, and the only open choices are finitely many nonzero minors.

Primary references for context: [Abo–Ottaviani–Peterson, arXiv:math/0607191](https://arxiv.org/abs/math/0607191), Propositions 4.7/4.9 (equal widths and one-apart case); [Catalisano–Geramita–Gimigliano, arXiv:math/0609054](https://arxiv.org/abs/math/0609054), Theorem 2.4 and Example 2.10. No claim of priority or formal Lean verification. All ranks here follow from the two explicit adjacent witness constructions, not the finite replay.
