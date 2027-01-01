# Balanced bilateral star splitting for even growing width gap

Status: mathematical proof over algebraically closed characteristic zero only. No Lean claim, no assertion of priority. Uses split tangent geometry and cluster phase from the independently audited PROOF.md in aop-fourfactor-arbitrary-residue-clusters-20270101 and the Fourier cluster row-independence/assembly in aop-fourfactor-fourier-residue-gate-20270101. Both inputs' elementary identities are restated where needed. The finite-field replay, when supplied, is diagnostic; the general result follows from the proof.

## Theorem

Let k=2m≥4 be even, y=m−1. Then format (2,2,b,b+k) is nondefective at every rank if b is divisible by m with b≥2m². More generally, write b=mL+s, 0≤s<m. Let \(\ell_m(s)\) be the minimum quotient-block loss in the Fourier cluster assembly: \(\ell_m(0)=0\), for 0<s≤p=⌊m/2⌋ let
\[
 \ell_m(s)=\min\{s,\,1+2\lceil(p-s)/2\rceil\},
\]
and for p<s<m let
\[
 \ell_m(s)=\min\{2\lceil(m-s)/2\rceil-1,\,1+s-p\}.
\]
If \(L-\ell_m(s)\ge 2m\), every rank has expected dimension. In particular
\[
 b\ge m\bigl(2m+\lfloor m/4\rfloor+1\bigr)
\]
suffices without divisibility. Here \(k^2-1<S=2b+k+1\) under all these gates since b≥2m², so the adjacent critical ranks really are \(r_+=2b+k-1,\ r_-=2b+k-2=2b+2y\). The previously proved all-residue upper result gives r_+, so here we prove independence of r_- complete affine tangents. The threshold is now approximately \(0.5625 k^2\); for m|b it is \(0.5 k^2\), close to the change of critical-rank arithmetic. We count neither odd k nor the range \(k^2-1\ge S\) as newly solved.

## 1. Physical bilateral construction

Name the two binary factors D,A, then B,C. Use D basis e_L,e_R, B basis e_i (i=1,…,b), C=U⊕H with U basis f_i and
\[
 H=\langle g_0,g_*\rangle\oplus H_L\oplus H_R,\qquad
 H_X=\langle g^X_1,\ldots,g^X_y\rangle,\quad \dim H=2y+2=k.
\]
Let \(\rho_l=l\). The y left stars have C marks \(h^L_l=g^L_l+\rho_l g_*\), and the y right stars have \(h^R_l=g^R_l+\rho_l g_*\). For each ordinary index i choose a vector \(d_i\in K^y\) and scalar \(c_i\). Set
\[
 h_i=g_0+\sum_l d_{i,l}(g^L_l+g^R_l)+
                (c_i+\sum_l\rho_l d_{i,l})g_*.
\]
Thus modulo the left-star C span, \(h_i\) has image \(g_0+\sum_l d_{i,l}g^R_l+c_i g_*\), and modulo the right-star C span it has the identical coefficient expression with L instead of R. There are b ordinary points on each half:
\[
\begin{split}
 {\rm left}\ i:&\quad(e_L+\tau\lambda_i^L e_R)\otimes(1,s_i)\otimes e_i\otimes f_i,\\
 {\rm right}\ i:&\quad(e_R+\tau\lambda_i^R e_L)\otimes(1,t_i)\otimes e_i\otimes(f_i+h_i).
\end{split}
\]
Take \(s_i=\varepsilon t_i\), ε≠0,1. Stars in half X have fixed D component e_X, distinct A slopes S_l (left) or T_l (right) to be chosen generically, B vector \(\sum_i v^X_l(i)e_i\) and C mark \(h^X_l\). Each half thus has b+y points, total r_-.

Choose the ordinary indices by the Fourier residue assembly stated above: there are at least 2m regular clusters, each containing one index of every group G=1,…,m; remaining special clusters (if any) are the previously proved positive residual and Fourier negative/half sizes. Write \(t_i=z_H+\delta a_i\) for index i in cluster H with distinct nonzero rational centers z_H, and distinct local coordinates a_i in that cluster; special Fourier a_i may be algebraic roots of unity. At actual nonzero generic δ all t_i, s_i are nonzero and distinct and avoid the respective star slopes.

In regular clusters set \(\rho_G=G\) for G≤y and \(\rho_m=0\), \(v_l^L(i)=v_l^R(i)=\rho_G^{l-1}\) (with \(0^0=1\)). Choose d_i=e_G for G≤y and 0 for G=m (e_G in K^y), \(\lambda_i^X=\lambda_G^X\) with distinct nonzero group rates in each half. In each regular cluster center z let \(A_0(z),A_1(z),\ldots,A_y(z)\) be arbitrary independent scalar parameters (values on the different centers), and set \(c_i=A_0(z)+A_G(z)\), where \(A_m(z)=0\).

In a nonregular cluster, take the exact local data from the positive residue or Fourier construction, identically for both halves: the y-dimensional base components of its local \(d_i\) are our d_i, the spare component is c_i, and its chosen v_l(i), \(\lambda_i\) and a_i are used on both halves. Those already proved local ordinary derivative row-rank lemmas hold in the y+1-dimensional base/spare β space. No regular group description is needed on such points.

## 2. Central core and exterior conditions

Put W=A⊗B. For either half X, all b+y ordinary and star W marks \(q^X_j\) are independent, and all b+y C marks \(w^X_j\) are independent. For W marks, modulo its ordinary q_i, star l has slope-complement coordinates \((S_l-s_i)v_l^L(i)\) or \((T_l-t_i)v_l^R(i)\). On the many regular clusters of each group there are at least two distinct t_i (and s_i), so the vanishing of any combination gives the coefficient of t_i (or s_i) zero groupwise. Vandermonde independence across groups then gives zero coefficients. For C marks use the f_i projections and the independent h^X_l. Additionally \(T_{q_j}+P_X=W\) for all points of either half, where \(P_X=\langle q^X_j\rangle\): the tangent to the two-factor Segre in W offers one slope on every B-row, and the ordinary q_i provide the complementary slopes (in an ordinary point's own row its tangent is already full).

Let \(W_X=\langle w^X_j\rangle\). Central core tangents in half X span exactly \(P_X\otimes C+W\otimes W_X\). Indeed C-replacements give the first summand, and the last tangent-sum property yields \(W\otimes W_X\) modulo it. The remaining quotient is \((W/P_X)\otimes(C/W_X)\). This quotient has dimension \((b-y)(c-b-y)=(b-y)(y+2)\), the codimension of the core span in that block.

Detailed left-block conormal: after just the ordinary left W and C marks, it is \(F(x,e_i,z)=\det((1,s_i),x)\,\alpha_i(z_H)\). The left-star C marks require each α_i to vanish on all h^L_l, leaving \(b(y+2)\) free components. The left-star W marks additionally impose the y(y+2) conditions
\[
 \sum_i (S_l-s_i)v_l^L(i)\alpha_i(z)=0
 \quad(l=1,\dots,y;\ z\text{ in a fixed basis of }H/\langle h^L_l\rangle).\tag{L}
\]
In that quotient choose basis \(g_0,g^R_1,\ldots,g^R_y,g_*\). The b ordinary exterior right D-columns have slope differences \(t_i-s_i\neq0\) and C mark \(f_i+h_i\) projecting to \(g_0+\sum d_{i,l}g^R_l+c_i g_*\). Their conditions can be imposed first, independently on this β-parameter space (before the left-star W conditions). Write
\[
 \alpha_i(z_0g_0+z')=t_i^{-1}\beta_i\left(z'-z_0
                (\sum_l d_{i,l}g_l^R+c_i g_*)\right),\ 
 z'\in\langle g^R_1,\ldots,g^R_y,g_*\rangle. \tag{B}
\]
There are b(y+1) β-components. The remaining right-star exterior radial conditions are
\[
 R_l=\sum_i v^R_l(i)(T_l/t_i-\varepsilon)\beta_i(h^R_l)=0.\tag{R}
\]
We will prove independence in β of the y(y+2) rows (L), y rows (R), and y(b+y) right-core kernel derivative rows together. In particular then (L) and (R) are independent after imposing ordinary exterior columns. The central full core conormal on the left was obtained by (L) before ordinary exterior; thus imposing all b+y exterior columns drops its dimension by exactly b+y. This proves exterior independence relative to left core.

The analogous assertion on the right will follow by symmetry and common genericity. This is sufficient: the central tangent kernel then consists precisely of the two halves' internal core kernels, not any cross relations involving exterior columns. In each half the independent W/C marks and \(T_{q_j}+P_X=W\) imply exactly y kernel relations per point (after use of C-columns and modulo own radial). The b+y points in one half give y(b+y) kernel rows. Opposite D-derivatives of the core relations land only in the opposite half. If both maps are injective modulo their opposite cokers, they are jointly injective.

## 3. Right-core derivative rows in the left conormal

Use the actual kernel basis of the previous proof: at an ordinary right point j one for every star l with W vector
\[
 q^R_{*l}+\sum_{i\ne j}
 \frac{(t_j-T_l)v^R_l(i)}{t_i-t_j}q^R_i .
\]
At star l the relations with star h≠l and with ordinary combination \(\sum_i v_l^R(i)q_i^R/(t_i-T_l)\) yield y independent rows at that star when T_l are distinct. Under D-motion, the derivative of the relation using \(\sum_h a_h q_h\) at point j is \(\sum_h(\lambda_j-\lambda_h)a_hq_h\otimes w_j\) into the other half. These are the actual physical derivatives; motion rates of both sets of stars are zero. Pairing with (B), the ordinary derivative rows are exactly identity (2) of the cluster proof with \(d_i^R=\sum_l d_{i,l}g^R_l+c_i g_*\), \(v_l^R\), \(\lambda_i^R\); after scaling by \(\delta/((1-\varepsilon)(t_j-T_l))\), their coefficient limits exactly decouple cluster-wise. The star derivative rows (up to nonzero scalar choices) pair as
\[
 S_{lh}=\sum_i\lambda_i^R v_h^R(i)/(t_i-T_l)\, \beta_i(h^R_l)
 \quad(l,h=1,\dots,y). \tag{S}
\]

At each regular cluster center z, write \(\xi_i=\beta_i(g_*)\) and change coordinates \(U_{i,l}=\beta_i(g_l^R)+A_l(z)\xi_i\). The uniform offset A_0(z) cancels within differences \(d_j^R-d_i^R\); thus the limiting ordinary rows within the cluster, after the coordinate change, depend only on the U coordinates. They are independent there since that cluster has one point per group and the deleted-group Vandermonde matrix is invertible; group difference vectors between the affine basis of size m span the y-dimensional base. Nonregular clusters use their unchanged local row-independence proofs on all their β-coordinates. All ordinary right-core derivative rows are therefore jointly independent at the coefficient limit, with zero component on the regular ξ coordinates.

It remains to show independence of the projected rows (L),(R),(S) on those very regular ξ coordinates. At the coefficient limit δ=0, write \(v_l(G)=\rho_G^{l-1}\), \(\lambda_G=\lambda_G^R\) and \(\rho_l=l\). The y(y+2) rows (L) on regular ξ have coefficients (up to signs)
\[
 v_l(G)(S_l/z-\varepsilon)\,f(z),\quad f=1,A_0,A_1,\dots,A_y.
\]
This follows because \(\beta_i(g_l^R)=U_{i,l}-A_l(z)\xi_i\), and \(\beta_i(d_i^R)=U_{i,G}+A_0(z)\xi_i\) with \(U_{i,m}=0\). The rows (R) and (S) have coefficients respectively
\[
 v_l(G)(T_l/z-\varepsilon)(\rho_l-A_l(z)),\qquad
 \lambda_G v_h(G)(\rho_l-A_l(z))/(z-T_l).
\]
They depend rationally on the parameters, with denominators required nonzero.

## 4. Full-rank polynomial specialization of the regular ξ rows

To prove a nonzero minor of this one-side projected matrix, specialize **only for this rank witness** \(S_l=0\) for all left-star slopes. These slopes need not be distinct to write (L), and the right-core derivative basis requires the T_l distinct, not the S_l. In the eventual construction both sets will be distinct by openness. Choose distinct nonzero T_l, nonzero ε≠1, all centers distinct nonzero and avoiding the T_l. Set temporal values
\[
 G_l(z)=z^{2l-1},\qquad
 A_l(z)=\rho_l-(z-T_l)G_l(z),\qquad A_0(z)=z^{2y+1}.
\]
Let
\[
 F_A=\langle 1,A_0,A_1,\dots,A_y\rangle,\quad
 F_C=\langle G_1,\dots,G_y\rangle
\]
in the evaluation-vector space on the ≥2m=2y+2 regular centers. They have dimensions y+2 and y, and are disjoint: the polynomials in their union have an ordinary degree-triangular basis with degrees 0,1,…,2y+1. Evaluation at ≥2y+2 distinct points is injective on these polynomials. Let \(V=\langle v_l\rangle\subset K^m\) be the dimension-y Vandermonde column space on groups, and \(\lambda V=\mathrm{diag}(\lambda_G)V\). Choose the distinct nonzero group rates \(\lambda_G\) so that every v_l has nonzero image modulo \(\lambda V\). This is a nonempty generic condition: a normal \(n=(n_G)\) of the Vandermonde hyperplane V has all entries nonzero by its deletion minors, a normal of \(\lambda V\) is \(n_G/\lambda_G\), and each evaluation \(\sum_G n_Gv_l(G)/\lambda_G\) is a nonzero rational function of independent λ_G (at least one v_l entry is nonzero). Simultaneous avoidance of finitely many zeros and coincidences is possible over an infinite field.

The rows (L) on regular ξ now give exactly independent tensors forming \(V\otimes F_A\), and rows (S) give independent tensors \(\lambda V\otimes F_C\). Their spans are disjoint by the temporal direct sum. The remaining y (R) rows are \(v_l\otimes B_l\) with
\[
 B_l(z)=(T_l/z-\varepsilon)(z-T_l) z^{2l-1}.
\]
These are polynomials in \(F_A+F_C\). Modulo F_A, they give
\[
 B_l\equiv T_l G_l-T_l^2 z^{2l-2}.
\]
For l=1 the final term is constant and zero mod F_A. For l>1 the even power \(z^{2l-2}\equiv T_{l-1}G_{l-1}\) mod F_A because \((z-T_{l-1})G_{l-1}=\rho_{l-1}-A_{l-1}\). The resulting y representatives in F_C are triangular in G_l with nonzero diagonal T_l. Quotienting by \(V\otimes F_A\) and then \(\lambda V\otimes F_C\), the images lie in \((K^m/\lambda V)\otimes F_C\), where every projected v_l is nonzero and the temporal representatives form a basis. Thus these y rows remain independent. All (L),(R),(S) rows are linearly independent on the regular ξ coordinates.

Consequently the full augmented row matrix of Section 3, after coefficient rescaling and the cluster coordinate change, is independent at the limit δ=0 for this parameter specialization. This is a nonzero rational minor condition in the parameters \(z_H,\varepsilon,S_l,T_l,\lambda^L_G,\lambda^R_G,A_h(z_H)\) with independent values at each cluster, and remains a nonempty open condition when both S and T are required pairwise distinct in their respective sets. The ordinary row rank on nonregular clusters is unaffected, as it uses only the rescaled within-cluster limit with their own fixed data, and all needed row scalars are nonzero on the parameter open. No condition at the limit requires actual t_i in one cluster to be distinct; their actual distinctness is restored at nonzero δ.

## 5. Common genericity, central kernel, and lifting both sides

The right-block assertion (left-core derivative rows plus right-star W constraints and left-star radial constraints) has a nonempty open by exchanging the two D axes, the left/right H sets, and replacing the C base by \(f'_i=f_i+h_i\) with the H coordinates negated. In these new coordinates the new left ordinary C marks are f'_i and the new right are \(f'_i+h_i'\), where \(h_i'\) has the same component parameters as h_i in the negated H basis. Star C marks may gain an overall sign, irrelevant to their one-dimensional points and tangent spaces as well as to rank of conditions. Thus this is exactly the same bilateral setup with labels L,R exchanged, \(\varepsilon'=1/\varepsilon,\ z'_H=\varepsilon z_H,\ \delta'=\varepsilon\delta\), unchanged local a_i and the corresponding swaps of S,T and λ rates. Independent regular A_h-values reindex to the rescaled cluster centers; the nonregular data are used identically in both halves. This is an involutive rational change of the allowed open parameter space, and transports the proven one-side rank condition to the other. Both are nonempty opens in the same irreducible parameter space, so they meet, also with all needed core mark and slope distinctions. Equivalently both can be imposed by choosing away from finitely many nonzero rational-function numerators.

Choose such common parameters, then actual sufficiently small nonzero δ outside the finite rank-exception set, since the rescaled first derivative coefficient matrices were of full required row rank at the limit. On each half the exterior columns are independent modulo its central core by Section 2. The central tangent kernel is thus the direct sum of the left and right internal core kernels. Their first derivative rows into the opposite cokernels are independent modulo the star W and radial equations defining that conormal: we proved these rows jointly independent with the exact conormal equations in the β-parameter space. Hence each derivative map is injective. Their images land in disjoint opposite D-blocks, so the whole derivative map from the central kernel to the central cokernel is injective. The elementary first-order pivot-minor lifting criterion gives full column rank \(r_-S\) for generic τ. Since r_+ is full by the prior all-residue upper theorem and these are the actual adjacent critical ranks, all secant dimensions equal the expected ones.

## Scope

The argument achieves the even-gap lower theorem under the stated regular-center residue gate. The mechanism uses both halves and consumes two y-star sets. It is not the earlier all-stars-on-one-side lower argument with a relabelled index. The actual upper-rank arithmetic shift when \(k^2-1\ge S\), and an equally balanced two-half construction for odd k with unequal star counts, are still separate research tasks. No formal Lean certification.
