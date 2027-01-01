# Two binary factors, arbitrary near-diagonal growing gap: remove divisibility by separated Cauchy clusters

Mathematical proof over an algebraically closed field K of characteristic zero. No Lean certification or claim of priority. This extends the independently audited divisible-gap proof (CP0758–0759, PROOF.md SHA-256 c32fb68888a0a24b702ba4a55473239912d144bc7a51edc86e5fa90fb42b13a9), using its elementary split-tangent and first-order matrix-lifting lemmas. The finite-field replay gives exact diagnostics at selected parameters; the quantified theorem follows from this proof.

## Scope and rank arithmetic

For factors of VECTOR dimensions (2,2,b,b+k), write c=b+k, N=4bc, S=2b+k+1. Let \(r_+=2b+k-1,\ r_-=r_+-1\). Then \(r_+S-N=k^2-1\). Our results are:

1. For every integer k≥2 and b≥k, \(\sigma_{r_+}\) fills the ambient space. If \(k^2-1<S\), this is the true upper critical rank; otherwise this is merely the stated upper bound.
2. Let k≥3, m=k−1, y=k−2=m−1. Write \(b=mL+s\) with \(0\le s<m\). If s=0 and L≥k, the previous divisible-group lower proof applies at \(r_-\). If \(1\le s<m\) and \(L-s\ge m+1\), we prove \(r_-\) independent full affine tangents, with no divisibility condition.
3. Consequently for all integers k≥3 and b≥2(k−1)^2 both ranks have maximal possible dimension and
\[
 \dim \sigma_r=\min\{r(2b+k+1),4b(b+k)\}-1\quad\text{for all integers }r\ge1.
\]
Indeed \(L\ge2m\), so \(L-s\ge m+1\) when s>0, and \(L\ge k\) when s=0. These gates imply \(k^2-1<S\) (e.g. at b=2m², \(S=4m²+m+2>(m+1)^2-1\)), and b≥k. They also hold for k fixed and all sufficiently large b, or k increasing with b under the displayed exact bound. For k=2 the prior gap-two proof gives all b≥2; gap three was already proved for every b≥2 in its special supplement. No assertion is made about the remaining larger gaps (including those where the true critical arithmetic differs).

## Split coordinates and previously proved elementary identities

Name the four factors D,A,B,C, with D=⟨e_L,e_R⟩, A of dimension two, B=⟨e_i:1…b⟩, C=U⊕H and bases f_i for U, \(g_0,\dots,g_{k-1}\) for H. Let \(W=A\otimes B\). Choose distinct nonzero rational t_i, ε≠0,1 with distinct εt_i, and no t_i equal to a star slope T_l. The b left points are \(e_L\otimes u_i\otimes f_i\), \(u_i=(1,\varepsilon t_i)\otimes e_i\). The b ordinary right points have \(q_i=(1,t_i)\otimes e_i,\ w_i=f_i+g_0+d_i\), \(d_i\in H'=\langle g_1,\dots,g_{k-1}\rangle\), with D-component \(e_R+\tau\lambda_i e_L\). Star l has
\[
 q_{*l}=(1,T_l)\otimes\sum_i v_l(i)e_i,\quad
 w_{*l}=h_{*l}\in H',\quad D=e_R+\tau\lambda_{*l}e_L.
\]
In each application the q_j and w_j will be separately independent (including all stars). Put \(P_0=\langle q_j\rangle\), \(W_0=\langle w_j\rangle\). At τ=0, the jointly spanned tangent space splits by the two D-axes.

* In the right block, right core tangents supply exactly \(P_0\otimes C+W\otimes W_0\). Replacing C gives the first summand; for every j, the two-factor affine tangent \(T_{q_j}\) satisfies \(T_{q_j}+P_0=W\) because it supplies a slope on every B row and the ordinary q_i supply the complementary slopes (for ordinary j, the own row is already full). The exterior columns from left D-motion project to \(u_i\otimes f_i\) in \((W/P_0)\otimes(C/W_0)\).
* In the left block the conormal of the left core tangents vanishes on U, and is \(F(x,e_i,z)=\det((1,\varepsilon t_i),x)\alpha_i(z_H)\), with independent \(\alpha_i\in H^*\). This follows by the two distinct slopes on each off-diagonal B/U coordinate and the full A variation on its diagonal. Its dimension bk gives independence of the b left core tangents, of total dimension \(b(b+c)\). Imposing the ordinary exterior right radials forces exactly \(\alpha_i(g_0+d_i)=0\) (one independent condition per i); hence write
\[
 \alpha_i(z_0g_0+z')=t_i^{-1}\beta_i(z'-z_0d_i),\quad \beta_i\in (H')^*.
\]
The star-l exterior radial form on β is
\[
 R_l=\sum_i v_l(i)(T_l/t_i-\varepsilon)\beta_i(h_{*l}). \tag{1}
\]

For ordinary target j and each star l, the vector
\[
 v_j^l=q_{*l}+\sum_{i\ne j}\frac{(t_j-T_l)v_l(i)}{t_i-t_j}q_i
\]
is in \(T_{q_j}\), by comparing the slope of each off-diagonal B row to t_j. For any \(\sum_h a_hq_h\in T_{q_j}\), use its core tangent at right point j tensored with w_j and subtract the sum of \(a_h\) of the right point h C-replacement with direction w_j. This is a central kernel vector, whose first derivative has left component
\[
 \sum_h(\lambda_j-\lambda_h)a_hq_h\otimes w_j.
\]
For the particular \(v_j^l\), its pairing with β is
\[
 D_{jl}=\sum_{i\ne j}v_l(i)\left[
 (1-\varepsilon)(\lambda_j-\lambda_i)\frac{t_j-T_l}{t_i-t_j}
 +(\lambda_j-\lambda_{*l})(T_l/t_i-\varepsilon)
 \right]\beta_i(d_j-d_i). \tag{2}
\]
The second term may include i=j with zero contribution. Indeed the ordinary slope determinant is \((1-\varepsilon)t_i\) and the star determinant is \(T_l-\varepsilon t_i\), whose t_i factors cancel the normalization of α_i.

In the lower applications, using a basis of each point's tangent space (not redundant columns), the right-core kernel has exactly y relations per right point when there are y stars: each \(T_{q_j}\cap P_0\) has dimension y+1 by the dimension formula, including the own radial q_j already represented by C-replacements. Modulo the independent \(q_j\otimes C\) columns, contributions from \(T_{q_j}/Kq_j\) for different j split by the independent w_j. At ordinary j the y vectors above are independent modulo q_j by their distinct star coefficients. At star target *l with distinct T_h, a remaining basis consists of
\[
 q_{*h}-\sum_i\frac{(T_h-T_l)v_h(i)}{t_i-T_l}q_i\quad(h\ne l),\qquad
 \sum_i\frac{v_l(i)}{t_i-T_l}q_i.
\]
The first type has slope T_l on all rows; the last projects in the slope-complement to v_l, allowed by the A-axis variation at *l. Their star coefficients and last nonzero ordinary vector give independence modulo \(q_{*l}\). If all stars have motion rates zero, the corresponding derivative rows, up to nonzero scalar factors (including differences T_h−T_l), are
\[
 S_{lh}=\sum_i\frac{\lambda_i v_h(i)}{t_i-T_l}\beta_i(h_{*l}),\quad l,h=1,\ldots,y. \tag{3}
\]

Recall the first-order lifting criterion: for a tangent matrix J(τ), the derivative map from \(\ker J(0)\) to \(\mathrm{coker}\,J(0)\) increases generic rank by at least its rank. This follows by constant row/column operations isolating the pivot identity block of J(0), then adjoining a nonzero minor of the induced first-derivative lower-right block; its corresponding leading coefficient in the enlarged minor is nonzero. Full surjectivity gives full row rank; full injectivity gives full column rank. Core-tangent basis choices are fixed on A,B,C and can be used for all τ since only the D-coordinate changes, with a fixed complementary D-direction at each point. Terracini's lemma and openness of a maximal rank minor give the generic secant conclusions.

## Upper rank: all residues via moving stars

Take k groups indexed G=1,…,k, all nonempty and sizes n or n+1, where b=kn+u and u groups are larger. Let d_i=d_{G(i)}, where d_G=g_G for G<k and d_k=0, with \(\lambda_i=G(i)\). Take k−1 stars, \(T_l=0,\ h_{*l}=g_l,\ v_l(i)=G(i)^{l-1}\). Choose pairwise distinct motion rates \(\lambda_{*l}=k+l\). The k group columns of the (k−1)×k matrix \(v_l(G)\) are Vandermonde; any k−1 are independent and any subset of ≤k−1 is independent. Independence of the q_j follows modulo the ordinary q_i by projecting the star vectors to \(-t_i v_l(i)\) on the slope complements. Independence of w_j follows from their f_i coordinates and independent g_l. The quotient \(C/W_0\) is one-dimensional, with all f_i projecting to −g_0; the images of u_i span \(W/P_0\) since their ordinary slope differences are nonzero. Thus the right block is full.

For fixed β use equations (2) at the coefficient limit ε=0 (t_i=i), where their star terms vanish. This limit only evaluates matrix coefficients in the abstract β-parameter space; it is not claimed to be an actual conormal at ε=0. For target j in group J, any deleted-group Vandermonde minor is invertible, and λ_J−λ_G≠0 for G≠J. The equations decouple into partial-fraction conditions for every ordered pair G≠J:
\[
 \sum_{i\in G}\frac{\beta_i(d_J-d_G)}{t_i-t_j}=0\quad (j\in J). \tag{4}
\]
If \(|G|\le|J|\), the numerator of the partial fraction sum with poles t_i (using denominators z−t_i) has degree ≤|G|−1 and enough roots to vanish; all residues vanish. If \(|G|=|J|+1\), the numerator is a scalar multiple of the monic degree-|J| product of target roots. Its coefficient is the residue sum \(B_G(d_J-d_G)\), where \(B_G=\sum_{i\in G}\beta_i\). If this sum is zero all residues vanish. Thus the small source groups have every β_i zero (the d_J−d_G form a basis), and all remaining conormal components in the limiting equations are determined by the B_G on large source groups.

For every pair of stars l≠h, \(q_{*h}\in T_{q_{*l}}\) since their A-slopes both vanish. Use its true B-axis replacement at point *l and subtract the *h C-axis replacement with direction \(h_{*l}=g_l\). The derivative left image is \((\lambda_{*l}-\lambda_{*h})q_{*h}\otimes g_l\). Pairing with β and dividing by \(-\varepsilon(\lambda_{*l}-\lambda_{*h})\) yields exactly \(\sum_G v_h(G)B_G(g_l)\), independent of ε. Diagonal h=l yields this same row from the true exterior star radial (1), divided by \(-\varepsilon\). All these row scalings are legitimate at ε≠0. Together they give, for each l, all k−1 Vandermonde equations on \(B_G(g_l)\). There are at most k−1 larger groups because 0≤u<k, and small groups have no β; hence all B_G=0. Equation (4) now kills every remaining residue and β. Consequently the limiting ordinary derivative rows plus the rescaled actual radial and star-star rows are injective on the β-parameter space. The nonzero maximal minor persists for sufficiently small nonzero rational ε; then it shows surjectivity of the first derivative map to the left conormal's dual. The right block was already full. Thus rank r_+ gives full ambient tangent span for all b≥k.

## Lower rank: unequal residues via separating Cauchy clusters

Assume k≥3 and write m=k−1,y=m−1, b=mL+s with \(1\le s<m\), \(L-s\ge m+1\). We take y stars with distinct fixed negative rational slopes, e.g. \(T_l=-l\), all motion rates zero. Group parameters remain \(\lambda_G=G\), \(\rho_G=G\) for G≤y and \(\rho_m=0\); let
\[
 v_l(i)=\rho_{G(i)}^{l-1},\quad h_{*l}=g_l+\rho_l g_{y+1}.
\]
Use \(0^0=1\) in the first column. The group-coordinate matrix has all deleted-group minors invertible. Group reference vectors \(d_G^0=g_G\) for G≤y and \(d_m^0=0\) form an affine basis of the y-dimensional base space. We will choose \(d_i=d_{G(i)}^0+a_i' g_{y+1}\) with a_i'=0 or1, explained below. Fix ε=1/2.

Partition the ordinary indices into \(L-s\) regular clusters, each with exactly one point of every one of the m groups, and one residual cluster with s+1 points in each of groups 1,…,s (large) and s points in each other group (small). This uses \(m(L-s)+(ms+s)=b\) ordinary points. In the residual cluster choose one distinguished point in each large group, and set its a_i'=1; all other a_i'=0. Give each cluster h a distinct positive rational center z_h, each member i a distinct local positive coordinate a_i within that cluster (e.g. consecutive integers), and set \(t_i=z_h+\delta a_i\). Choose positive rational δ sufficiently small; then all t_i are distinct, positive, and differ from the negative star slopes. We use limits δ→0 only on specified rescaled row matrices.

### Central blocks and right-exterior independence

Modulo q_i the star vector q_*l has coordinate row i equal to \((T_l-t_i)v_l(i)\) in the slope complement. The y such vectors are independent: for every G the regular clusters supply ≥2 distinct t_i with that group, so in a vanishing combination the coefficient of t_i forces \(\sum_l a_l v_l(G)=0\) for each G, and Vandermonde independence gives a_l=0. Thus all q_j independent; all w_j independent by their ordinary f_i projections and the independent h_*l. Identify \(W/P_0=K^b/M\) where \(M=\langle((T_l-t_i)v_l(i))_i\rangle\). Identify \(C/W_0\) with span of the classes g_0,g_{y+1}. The classes of f_i are \(-g_0+(\rho_{G(i)}-a_i')g_{y+1}\). The u_i have nonzero scalar slope-difference factors times coordinate images in K^b/M. Therefore the b right exterior columns are independent iff \(x\in M,\ \rho'x\in M\) implies x=0, with \(\rho'_i=\rho_{G(i)}-a_i'\).

Restricting both expressions \(x_i=\sum_l a_l(T_l-t_i)v_l(i)\) and \(\rho'_ix_i=\sum_l b_l(T_l-t_i)v_l(i)\) to regular clusters gives coefficient and constant equalities in t_i for each G, since on those clusters a_i'=0 and there are ≥2 t_i. They are
\[
 \rho\sum_l a_l\rho^{l-1}=\sum_l b_l\rho^{l-1},\quad
 \rho\sum_l T_la_l\rho^{l-1}=\sum_l T_lb_l\rho^{l-1}.
\]
The two polynomial differences of degree at most y have m=y+1 roots ρ_G, so they are identities. The first gives \(a_y=b_1=0,\ b_{l+1}=a_l\); the second gives \( (T_l-T_{l+1})a_l=0\) for l<y. All a_l vanish. This proves independence of right exterior columns, using only the regular clusters.

### First-order rows: decouple clusters in the finite limit

The ordinary kernel derivative rows D_jl in (2) are rescaled by \(\delta/((1-\varepsilon)(t_j-T_l))\), valid at nonzero δ. At δ=0 their limits are
\[
 \sum_{\substack{i\text{ in the same cluster as }j\\i\ne j}}
 v_l(i)(\lambda_j-\lambda_i)\frac{\beta_i(d_j-d_i)}{a_i-a_j}. \tag{5}
\]
Indeed within the same cluster \(t_i-t_j=\delta(a_i-a_j)\); outside, the difference tends to a nonzero difference of centers; the star term in (2) stays finite and vanishes after multiplication by δ. Thus the limit rows split exactly by clusters. At any target j in G=J, the same-group contributions vanish because λ_i=λ_j there, even at perturbed points. For each j invert the deleted-group Vandermonde matrix, then divide by each nonzero λ_J−λ_G. This decouples every source group G≠J independently. Write \(\xi_i=\beta_i(g_{y+1})\) and, within source G, use base coordinates \(\eta_{i,J}=\beta_i(d_J^0-d_G^0)\) for J≠G (these are independent coordinates on the y-dimensional base). Each ordered group pair's rows now pair as
\[
 \sum_{i\in G}\frac{\eta_{i,J}+(a_j'-a_i')\xi_i}{a_i-a_j},\quad j\in J \tag{6}
\]
where both groups are restricted to the same cluster.

For a regular cluster all groups have size1 and no perturb, so all m y rows (6) are independent solely on base β and have zero ξ coefficients.

In the residual cluster, fix a source G. For targets J with |J|≤|G|, the row set is independent on its own η-coordinate block: Cauchy matrices with disjoint source and target nodes have maximal rectangular rank by the elementary numerator argument (or its transpose for more columns than rows). If G is large this covers every target. If G is small, |G|=s and the large targets J have s+1 rows against s η variables. For each such target their only dependence on η has every coefficient nonzero (deleting any one of the s+1 target rows leaves an invertible square Cauchy matrix). Since a_i'=0 for a small source, applying this dependence to (6) produces a nonzero multiple of the ξ row
\[
 \left(\frac{1}{a_i-a_{j_J}}\right)_{i\in G},
\]
where j_J is the unique distinguished point in that large target J. The s different large targets have s distinct distinguished nodes. These s rows on the s source ξ coordinates form an invertible square Cauchy matrix. Therefore all rows (6) for source G are independent (eliminate the separate η-coordinate blocks and then the remaining ξ rows). Source groups have disjoint variables, so the ordinary derivative rows in the residual cluster are independent. Taken with the regular clusters, all b y ordinary derivative rows in (5) are independent.

### Star derivative and exterior rows: use the untouched regular-cluster ξ coordinates

Project the actual star-exterior rows R_l of (1), together with the y² star kernel derivative rows S_lh of (3), to the ξ coordinates in regular clusters, and pass to δ=0. After dividing by the nonzero factors \(\rho_l=l\) in their ξ coefficients, on the point of group G in cluster center z we have rows
\[
 v_l(G)(T_l/z-\varepsilon),\qquad
 \lambda_G v_h(G)/(z-T_l),\quad l,h=1,\ldots,y.
\]
They are independent there. Indeed a linear dependence gives, for each G, at all \(L-s\ge m+1=y+2\) distinct positive centers z,
\[
 \sum_l A_l v_l(G)(T_l/z-\varepsilon)+
 \lambda_G\sum_{l,h}B_{lh}\frac{v_h(G)}{z-T_l}=0.
\]
Multiplication by \(z\prod_l(z-T_l)\) gives a polynomial of degree ≤y+1 with ≥y+2 roots; the rational function is identically zero for each G. At each distinct pole T_l, since λ_G≠0 we obtain \(\sum_h B_{lh}v_h(G)=0\) for every group, hence B_lh all vanish by Vandermonde independence. Taking the constant at infinity gives \(-\varepsilon\sum_l A_l v_l(G)=0\) for each G, so all A_l vanish. At δ=0, the ordinary rows (5) have zero coefficient in the ξ coordinates of the regular clusters (all their ordinary reference d_G^0 use only base coordinates). The star derivative and radial rows are thus independent jointly with every ordinary derivative row. The augmented nonzero rank minor persists at sufficiently small nonzero rational δ. Note that all denominators after the stated rescaling tend to nonzero numbers, so this is an ordinary finite coefficient limit, not an assertion that coinciding t values are allowed in the original geometry.

### Lower lifting

At such δ, the left core tangents and the b ordinary exterior columns are independent by the split conormal computation. The remaining y star radial conditions are independent by the augmented rank just established, so all left exterior columns are independent as well. Right exterior columns were proved independent separately. Hence the only kernel at τ=0 is the right-core one, of dimension y(b+y), with ordinary and star bases described above. The y(b+y) derivative rows (2),(3), together with the y radial rows (1), are independent in the abstract β-parameter space. This means the derivative rows remain independent modulo the span of the radial rows, i.e. as restricted to the actual left conormal. Thus the induced derivative map from the right-core kernel to the actual cokernel is injective. The first-order lifting criterion gives full column rank \(r_-S\) for generic τ. All coordinates and auxiliary perturbation parameters can be chosen in the rationals, since finitely many minors exclude only finitely many parameters in each successive one-dimensional choice.

## Remaining scope

This proof handles every residue whenever \(b\ge2(k-1)^2\), plus the sharper residue-dependent gates in the statement and earlier gap-two/three special families. It does not cover arbitrary larger k at fixed b, or transform the presently treated pair \(2,2\) into arbitrary minimum dimension. In particular the noncritical range \(k^2-1\ge S\) requires the actual neighboring critical ranks, not merely the upper bound \(r_+\). Primary comparison: Abo–Ottaviani–Peterson [arXiv:math/0607191](https://arxiv.org/abs/math/0607191) Prop. 4.7/4.9 equal and one-apart widths; CGG [arXiv:math/0609054](https://arxiv.org/abs/math/0609054) Thm 2.4 large unbalanced and Example 2.10 equal-width defect. No claim to new priority over all literature.
