# All residues at d=b−1 by an ordinary scalar channel between two Fourier blocks

**M.** In strict H3 write \(L=a+b-2,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r,\ d=E-L,\ \sigma=rL-cE\).
Suppose \(a\ge6,\ d=b-1,\ \alpha=a-1,\ L=\alpha u+s,\ 1\le s<\alpha\). Assume \(u\ge\max(s+4,\alpha-s)\). Then **all** corresponding \(c\) have full actual critical tangent rank. Together with the earlier integral case \(s=0\) and five-row calculation (pinned exact-fourier-incidence-and-quadratic-rounding/QUADRATIC_AND_ROUNDING.md), this covers every \(a\ge5,\ b\ge a^2,\ d=b-1\) without congruence, including the largest \(c\). Indeed \(b\ge a^2\) implies \(u\ge\alpha+3\ge s+4\), and in this regime the earlier gcd rule includes \(s=0\). No conclusion for all other \(d\) is asserted.

## 1. Block sizes and exact budget

Set \(T=2c-r,\ J=c-uT,\ \chi=\alpha-s\). We have \(E=2L-\alpha=2b+a-3,\ r=(a-2)b-a+3\), and
\[
       \alpha J-sT=\sigma,\qquad T\ge0,\quad J\ge0.
\]
For the first nonnegativity use \(T+1>(r-1)(\alpha-1)/(E+1)>0\) and integrality. A *lower* block has parameter \(v=u\), and an *upper* block has \(v=u+1\). For either take \(n_v=2v-1\) labels, with Gale coefficient matrix \(\Gamma_v\) of row rank \(v-1\). Their actual block maps are
\[
    \bigoplus_{i\in I_v}K_i\ \longrightarrow\ \mathbb C^{v-1}\otimes W,
    \qquad (H_i)\longmapsto \Gamma_v(H_i)_i .
\]
Here \(W\subset(A\otimes B)^*\) is the common annihilator of all \(r\) radial products of paired marks, and \(K_i\) is the subspace also annihilating the ordinary two-arm tangent at label \(i\). The domain minus codomain dimension is
\[
              n_v d-(v-1)E=L-\alpha v,
\]
namely \(s\) below or \(-\chi\) above. We prove the lower kernel has exactly \(s\) dimensions, the upper cokernel exactly \(\chi\), and the following stronger coupling. For a prescribed disjoint lower and upper block, **the actual linear map**
\[
 \mathrm{Mat}_{u,\,2u-1}\longrightarrow
    \mathrm{Hom}(\ker \mathrm{lower},\operatorname{coker}\mathrm{upper}),
 \qquad X\longmapsto\big[(H_i)_{i\in I_u}\longmapsto X(H_i)_i\big]
 \tag{1}
\]
is surjective generically. This is not deduced from dimensions.

## 2. Shared actual graph, with free vertical test matrix

Use the \(k=1\) mixed graph chart of the pinned MODEL.md, allowing a general two-plane \(F=\langle\beta,\eta\rangle\) in place of the group indicators. Take \(b\) coordinate second marks \(y_j\), \(\beta(y_j)=1\), with distinguished first marks \(x_j=w_j e_1+w_j^2e_2+e_3\). For labels of block \(v\), take all \(n_v\)-th roots of unity \(t_i\) and put \(w_i=\lambda_v t_i^v\) with nonzero \(\lambda_v\). Since \(\gcd(v,2v-1)=1\), powers are distinct within each block. By choosing the scales in the two blocks separately and choosing remaining \(w_j\) freely, all \(b\) values are distinct. Both label sets and an extra outside label \(o\) fit, because
\[
    b-4u-1=(\alpha-4)u+s-\alpha\ge0
\]
for \(\alpha\ge5,\ u\ge s+4,\ s\ge1\).

Choose \(g_0\) with \(\beta(g_0)=1\) and \(\eta(y_o)=0\). Alongside the \(b\) pairs above, use \(b-2\) pairs with first factor \(e_0\) and second factors a basis annihilated by \(F\), and \(G=a-4\) extra rows. In each of the \(G-1=a-5\ge1\) ordinary rows take the \(b-1\) eigenpairs \((e_l+\theta e_2,z_\theta)\) of a map \(M_l:B\to\ker\beta\) restricted to \(\ker\beta\). In the single mixed row take eigenpairs \((e_l+e_0+\theta e_2,z_\theta)\), plus \((e_l+e_2,Y)\) with \(Y=(I-M_l)^{-1}g_0\). We will first specialize \(Y=y_o\). The count \(b+(b-2)+G(b-1)+1=r\) is exact. The free coordinates in \(W\) are \(R\in F\), \(Q_1,Q_2\in B^*\) and \(G-1\) ordinary scalars \(c_l\). The distinguished row 3 is fixed by the \(b\) radial equations. Ordinary graph rows are \(-Q_2M_l+c_l\beta\); the mixed row is \(-R-Q_2M_l+(R(Y)-Q_2(g_0))\beta\). Thus \(\dim W=E\).

Give each block the degree-\(<v\) evaluation code \(U_v\) as \(\ker\Gamma_v\). Choose coprime \(R_{1v},R_{2v}\) each of degree \(v-1\), neither vanishing at any selected node, and independent together with \(1,z^{v-1}\). Set \(\eta(y_i)=-R_{1v}(t_i)/R_{2v}(t_i)\) on that block. At each selected label the subspace \(K_i\) has dimension \(d\): the vertical equations kill its own \(Q\) column and leave a distinct line on each of the \(b-1\) outside columns, the free \(R\) coordinate left after \(R(y_i)=0\) is fixed by the mixed equation because \(\eta(y_i)\ne\eta(Y)\), and the ordinary scalars are determined.

For a kernel tuple of a block, all coordinates are degree-\(<v\) evaluation lists. The constraints \(R(t_i)(y_i)=0\) force the coefficient pair of polynomials of \(R\) to be \(x_1(R_{1v},R_{2v})\) by the cross product of degree \(\le2v-2\) at \(2v-1\) distinct nodes, followed by coprimality. The vertical equations at column \(j\) force the polynomial
\[
          Q_{1j}(z)+( \lambda_v z^v+w_j)Q_{2j}(z)
\]
to vanish at all \(2v-1\) nodes; even at an own node the two entries are both zero. Hence this polynomial is \((z^{2v-1}-1)S_j\) with constant \(S_j\). Comparing top and bottom coefficients gives
\[
 Q_{2j}=\lambda_v^{-1} z^{v-1}S_j,\qquad
 Q_{1j}=-(1+w_j\lambda_v^{-1}z^{v-1})S_j.
\]
At own columns \(S_j=0\); at the \(B_v=b-n_v\) outside columns these are free variables. In particular every coordinate except the ordinary graph scalars is in the four-dimensional polynomial space \(D_v=\langle R_{1v},R_{2v},1,z^{v-1}\rangle\).

Write
\[
     N_v=\mathbb C^{n_v}\oplus
             (\mathbb C^{n_v}/U_v)^{G-1},\qquad
     t_v=(R_{1v}|_{\mathrm{nodes}},0,\ldots,0).
\]
After eliminating the ordinary scalars, all graph conditions are precisely
\[
                       A_v S=x_1 t_v,\qquad A_v:\mathbb C^{B_v}\longrightarrow N_v.
 \tag{2}
\]
Here \(A_v\) may be prescribed as **any** matrix in the unrestricted multiplier chart: for each outside column and selected node the coefficient multiplier of \(Q_{2j}\) can be arbitrary, and its factor \(\lambda_v^{-1}t_i^{v-1}\) is nonzero. The mixed multiplier is \(V_i=g_0+M_l y_i\), the ordinary one \(M_l y_i\); their respective \(\beta\)-values 1 and 0 follow by adjusting their own coordinate, invisible because the own column vanishes. Each ordinary output has freely prescribable lift from the quotient, including any linear map of the vertical variable \(S\) into \(U_v\). The multipliers on the two blocks are independent, as the selected \(y_i\) are disjoint basis elements. In particular,
\[
                   B_v+1-\dim N_v=L-\alpha v.
\]

## 3. A complete scalar transmission channel

For the lower block, prescribe an injection \(S:\mathbb C^s\to\mathbb C^{B_u}\), and a matrix \(A_u\) with \(A_u S(x)=x_1t_u\), inducing an isomorphism of a complement of the image of \(S\) with a complement of \(\langle t_u\rangle\) in \(N_u\). This is possible by the last dimension identity. Thus all solutions of (2) are precisely those parametrized by \(x\), with arbitrary \(x\in\mathbb C^s\), and the true kernel has dimension \(s\). In the first ordinary row choose its lift so that the resulting scalar \(c_1\) on \(S(x)\) is \(\sum x_j\rho_j\), where \(\rho_1,\ldots,\rho_s\) are independent polynomials modulo \(D_u\). This is possible because \(u\ge s+4\) and the first ordinary output vanishes modulo \(U_u\) on this subspace. Make the other ordinary scalars zero there. Consequently by taking arbitrary linear combinations of the lower-block label entries one can produce **every linear functional of \(x\)** in the pure \(c_1\) direction of \(W\), killing all other coordinates: annihilate \(D_u\) on the nodes and prescribe arbitrary values on the \(\rho_j\)'s. The evaluations are independent because \(n_u\ge u\). Applying this independently in \(u\) upper-block rows gives arbitrary maps from the lower kernel to \(\mathbb C^u\otimes\langle c_1\rangle\).

For the upper block choose a codimension-\(\chi\) subspace \(N'\subset N_{u+1}\) containing \(t_{u+1}\) and complementary to a \(\chi\)-plane of the first ordinary quotient summand: that summand has dimension \(u\ge\chi\) by hypothesis. Choose \(A_{u+1}\) to map its domain isomorphically to a complement of \(\langle t_{u+1}\rangle\) in \(N'\). Then (2) has zero kernel and its cokernel is \(\chi\)-dimensional. Moreover the ordinary direction \(\mathbb C^u\otimes\langle c_1\rangle\) maps onto the actual upper cokernel. Indeed for an arbitrary pure \(c_1\)-valued output of the Gale map choose a lift to the \(n_{u+1}\) labels of this same coordinate, possible since \(\Gamma_{u+1}\) is onto. Subtract the lift; the remaining unknowns lie in the right code. Only the first ordinary equation in (2) then changes, by the lift class modulo \(U_{u+1}\), and these classes give all of that quotient summand. Its image modulo \(N'\) has dimension \(\chi\). Equivalently, the pure output lies in the actual block image if and only if this class vanishes modulo \(N'\). This establishes (1) on the chart.

For clarity the sufficient single-channel hypothesis in this proof is \(u\ge\max(s+4,\alpha-s)\), automatic whenever \(b\ge a^2\).

## 4. Realization and simultaneous genericity

For fixed spectral-free multipliers and \(Y=y_o\), the properties actually needed are minimal local dimensions, exact block ranks, and surjectivity of (1). These are nonempty open conditions: at the specified minimal dimensions the kernel and cokernel are vector bundles on Grassmann charts, and (1) is an ordinary matrix of locally regular entries. The two **separate** pure-channel properties were needed only to witness their composite. Intersect the rank-open set with the open that \(y_i-V_i\) for all \(4u\) selected labels are independent in \(\ker\beta\); this second open is nonempty since taking all \(V_i=y_o\) works. Set \((I-M_l)y_o=g_0\) in the mixed row and complete the selected \(4u\) columns \(g_0+y_i-V_i\) to an invertible map preserving \(\beta\), possible by the stated independence. This realizes exactly \(Y=y_o\). Then release that special constraint in the irreducible family of invertible maps preserving \(\beta\), where all necessary matrix conditions remain open and nonempty. Intersect with the dense simple-spectrum conditions on the restrictions to \(\ker\beta\), and likewise for the ordinary rows, so the prescribed eigenpairs are literal actual pairs. Therefore (1) and the block rank conditions hold on a nonempty open of the unrestricted common pair configuration space and Gale coefficient matrices. For any finite list of prescribed source-receiver pairs the corresponding opens coexist by irreducibility: their individual witnesses need not use the same distinguished label coordinates.

## 5. Global assembly

If \(0\le J<T\), take \(T-J\) lower and \(J\) upper blocks. They use exactly \(r=2c-T\) labels, \(c\) total kernel-code dimensions and \(r-c\) total Gale rows. Start with this block diagonal Gale coefficient matrix. Add arbitrary entries in every upper row on every lower block's labels. The induced maps on kernels modulo upper images are independent instances of (1), so can realize **any** linear map from the direct sum of lower kernels to the direct sum of upper cokernels. Their dimensions satisfy \(\chi J-s(T-J)=\sigma\ge0\), hence choose an injection. Then all lower kernel variables vanish and, by upper injectivity, so do all remaining variables. The matrix has full row rank by its diagonal blocks.

If \(J\ge T\), take \(T\) upper blocks and \(J-T\) additional two-label one-row blocks. The latter are injective since two distinguished label normals have zero intersection in the same graph chart: different vertical slopes outside the two labels force their common \(Q\)'s to vanish, then the mixed and own \(R\) equations kill \(R\), and the graph scalars are zero. Intersect these open conditions on actual pairs. This case again yields \(r,c,r-c\) with exact counts and Gale injectivity.

As in the earlier proof, the full-row-rank Gale array has a \(c\)-dimensional right kernel giving actual third marks. Vanishing of the normal kernel is equivalent to full rank of the original three-arm tangent matrix. An ordinary full \(abc\)-row minor has degree at most \(2abc\), so polynomial interpolation gives the integer-grid witness. No arbitrary-subspace or independent-label assumption is made beyond nonempty open conditions on the common irreducible configuration space.

For the smaller earlier integer grid, apply the pinned `AUDIT_AND_SMALL_GRID.md` theorem identified in DEPENDENCIES.md to the established complex tangent rank. The large-grid interpolation sentence above is a separate elementary consequence.
