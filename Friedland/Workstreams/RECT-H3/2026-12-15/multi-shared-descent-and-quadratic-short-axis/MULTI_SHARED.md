# Multi-shared Möbius width descent, no old radial-rank hypothesis

**M.** Let \(4\le a\le b<c<a+b-2\), and choose any positive integer budget \(r_0\) with \(J=4r_0-a(b+c-a+2)>0\). Let \(\nu\) be the generic actual conormal dimension of \(r_0\) old literal tangent spaces at \((a,b,c)\). For the enlarged \((a,b+2,c+2)\) with \(r_0+a\) labels its generic actual conormal dimension is at most
\[
             \max(0,\nu-g),\qquad g=\min(J,a-3).
\]
For \(J\le a-3\), the decrement is \(\min(\nu,J)\). The old-label threshold is automatic for all \(a\ge4\): with \(s=c-b\), \(r_0-(b+c-2)=(a/2-2)(b-a)+(a-2)(a-4)/4+(a/4-1)s+J/4>0\). This uses no old expected independence, radial maximum-rank assumption, or fictitious transfer rows.

## 1. Actual tangent construction and shared restrictions

Take \(t=a-g\ge3\), a basis \(e_1,\ldots,e_a\) of the first factor, distinct \(u_j\), and write \(p_j=(1,u_j)\) in each new two-space of the second and third factors. Let \(\ell_j(W)=W_2-u_jW_1\). Use \(r_0\) genuine old marks, \(t\) pure new marks \((e_i,p_i,p_i)\) for \(i\le t\), and \(g\) actual shared marks
\[
               (e_s,y_s+p_s,z_s+p_s),\qquad s>t .
\]
Write a conormal as old diagonal \(T_0\), cross forms \(F_j(y,Z),G_j(Y,z)\), and new corner \(H_j(Y,Z)\), with subscript denoting evaluation at \(e_j\). The pure first arms at the \(t\) distinct \(p_i\) span the symmetric \(2\times2\) sector in every row. In each pure row \(H_j=0\) by its two own new-axis arms. In each shared row retain \(H_j=w_j(Y_1Z_2-Y_2Z_1)\). Pure old-axis arms give \(F_j=f_j(y)\ell_j(Z)\), \(G_j=\ell_j(Y)g_j(z)\) for \(j\le t\). Shared old-axis arms give, exactly,
\[
 F_j(y,Z)=f_j(y)\ell_j(Z)-T_{0,j}(y,z_j) Z_1,\qquad
 G_j(Y,z)=\ell_j(Y)g_j(z)-Y_1T_{0,j}(y_j,z),\qquad j>t .
\]
The own new-axis arms of shared mark \(s\) now imply
\[
 T_{0,s}(y_s,z_s)=0,\qquad f_s(y_s)=-w_s,\quad g_s(z_s)=w_s .
\]
Indeed the new second-axis arm evaluates to
\(\ell_s(Y)(g_s(z_s)-w_s)-Y_1T_{0,s}(y_s,z_s)\), and the new third-axis arm has the opposite wedge sign. The shared first arm along \(e_j\) is
\[
 T_{0,j}(y_s,z_s)+(u_s-u_j)(f_j(y_s)+g_j(z_s))
   -{\bf1}_{j>t}(T_{0,j}(y_s,z_j)+T_{0,j}(y_j,z_s))=0 .
\]
The wedge contributes zero since the two new factors are equal. For \(j=s\) this equation is redundant with its own new arms. In particular, when \(T_0=0\), at every shared \(s\) these equations are exactly
\(F_0(y_s)+G_0(z_s)=0\), where \(F_0=(f_j),G_0=(g_j)\), and they uniquely determine \(w_s\).

The old marks impose \(T_0\in\mathcal C_{\rm old}\). In the zero-old sector they impose the same two independent possible pair evaluations per sector as the one-shared proof: if old first vector is \(x\), the second vector \(y\) must annihilate \(F_0^t x,F_0^tD_u x\); the third similarly annihilates \(G_0^t x,G_0^tD_u x\). With fixed maps and \(x\) on the coordinate torus, any one nonzero sector of rank at least two costs at least two per old triple. Rank at most one of the pair has x-locus codimension at least \(k-1\) at map rank \(k\), by the union of kernels for the diagonal pencil. Rank zero has codimension at least \(k+1\) on the torus: if the two kernel conditions yield only codimension \(k\), their common kernel is \(D_u\)-invariant and hence a coordinate subspace, missing the torus. Thus both nonzero sectors at ranks at least three cost at least four jointly per old triple, even with shared \(x\): if one pair has rank zero, x already costs at least four; if both pair ranks are one, x costs at least two and the y,z ranks give two more; if one is one and the other two, the cost is at least five; otherwise y,z give four.

Rank-one maps cannot survive: either their first-output line is a diagonal eigenline, so generic \(r_0\) factor vectors would all lie in a hyperplane, or for those outside the second/third kernel hyperplane the first vectors lie in two independent hyperplanes, involving at most \(a-2\) such labels by full spark. The kernel hyperplane holds at most \(c-1\) labels even in the larger second/third factor. Since \(r_0>b+c-2\ge a+c-2\), this is impossible. Rank-two maps cannot survive either: their projective parameter dimension is at most \(2(a+c-2)-1<2r_0\), less than two conditions per old label. These calculations check the old generic rank strata used below.

## 2. Genuine derivative rows and the zero-old sector

Tilt only the \(t\) pure new marks towards old vectors \((dY_i,dZ_i)\), holding shared and old marks fixed. In each active row \(j\le t\), the pure first arm at \(i\ne j\) has its residual corner coefficient \((u_i-u_j)^2\) after eliminating the \(j\)-own new-axis arms. Therefore the annihilating linear combinations over the \(t-1\) ordinary indices give \(t-2\) genuine base kernel relations. At \(T_0=0\), their derivative equations are that
\[
 \frac{f_j(dY_i-dY_j)+g_j(dZ_i-dZ_j)}{u_i-u_j}
 \text{ is constant in } i\ne j .
\]
In inactive row \(j>t\), take the \(t-3\) relations on pure A-arm products annihilating \(1,u,u^2\). Their differentiated test is
\[
 \sum_i\alpha_i\{(u_i-u_j)(f_j(dY_i)+g_j(dZ_i))
           -T_{0,j}(dY_i,z_j)-T_{0,j}(y_j,dZ_i)\}=0 .
\]
The corner wedge has no derivative for these old-direction tilts. The total number of these literal test coordinates is
\[
 \mathcal A_g=t(t-2)+g(t-3)=a(t-2)-g.
\]

For \(T_0=0\), put \(U=\operatorname{im}F_0,V=\operatorname{im}G_0\), \(z=\operatorname{codim}(U+V)\). The vectors \(Q_i=F_0(dY_i)+G_0(dZ_i)\) vary independently through \(U+V\). In the tilt-test kernel every active coordinate sequence is affine in \(u_i\) (with the automatic \(i=j\) entry filled by its anchor), and each inactive coordinate may have precisely one additional mode: \((u-u_j)^{-1}\langle1,u,u^2\rangle\) is a three-dimensional space containing the affine modes. Its intersection with \((U+V)^t\) has dimension at most \(2(a-z)+g\), because an affine sequence valued in \(U+V\) at two different coordinates has both coefficients in \(U+V\). Thus the tilt rank is at least \(\mathcal A_g-(t-2)z\). In the single-sector case of rank \(k\), it is at least \(k(t-2)-g\).

For both nonzero sectors, write \(d,e\) for their image coranks. Exact pair Grassmann codimension for \(z=\dim(U^\perp\cap V^\perp)\) is \(q=z(a-d-e+z)\), and the matrix-stratum loss is \(D_0=d(b-a+d)+e(c-a+e)\). Each shared mark cuts \(\dim(U+V)=a-z\) in its independent old factors; \(w_s\) adds no parameters. Consequently after old plus shared conditions and projectivizing, the pair incidence dimension above the generic raw-data space is at most
\[
      a(b+c)-D_0-q-4r_0-g(a-z)-1 .
\]
Subtracting the tilt rank gives at most
\[
     -J+g-1+(a-2)z-q-D_0\le -J+g-1<0 .
\]
The inequality uses \(0\le z\le\min(d,e)\) and
\(z(d+e-z-2)\le de\le D_0\). This uniform incidence count permits fixed maps followed by all old/shared/tilt parameters; no independence of the unknown maps for generic realized data is assumed.

For a single sector of rank \(k\), the shared marks cost \(gk\), and subtracting its tilt rank gives at most
\[
          k(c+2-k)-2r_0+g-1
\]
(or with \(b\), a smaller bound). This is strictly negative. Indeed \(2r_0=ab-a\delta/2+J/2\) with \(\delta=a-(c-b)-2>0\). If \(c\ge2a-2\), the parabola gap is at least \(a\delta/2+J/2\), from maximizing at \(k=a\). Otherwise use \(m=(c+2)/2\), \(a,b\ge m\) and \(a+b=2m+\delta\); then
\(ab-a\delta/2-m^2\ge\delta(a-\delta)/2\ge(a-1)/2\).
In either case the gap is at least \((a-1+J)/2>g-1\), as \(g\le J,a-3\). Therefore no nonzero homogeneous sector survives for generic data/tilts. When \(T_0=F_0=G_0=0\) all \(w_s\) vanish by the shared equations.

## 3. Actual descent

The tested base conormal therefore injects into the old conormal by restriction, and its image lies in the kernels of all \(g\) scalar evaluations \(T_0(e_s,y_s,z_s)\). For fixed generic old marks, \(g\) generic rank-one evaluation vectors impose \(\min(\nu,g)\) independent constraints: the Segre vectors span the whole tensor space, permitting successive choices until that dimension is reached. Requiring their first factors to be part of an independent basis is a second nonempty open condition in the same irreducible parameter space. Choose the full basis generically. The preceding incidence proof, done in the coordinates of a fixed basis, transports under the corresponding invertible change of first-axis coordinates, so both opens can be imposed simultaneously. This gives the tested corank bound \(\max(0,\nu-g)\).

Finally each derivative test came from an actual base relation. Pivot a maximal constant block in the genuine tangent matrix over the one-parameter perturbation field; the first Schur term includes these derivative equations. A nonzero determinant of its max-rank minor gives the asserted upper bound on generic **literal** tangent corank. The construction adds exactly \(a\) rank-one marks and exactly two coordinates in each long axis. With zero corank it gives an actual nonzero maximal tangent minor and hence an integer-grid witness.

This does not by itself prove all short-third widths: the least-residue plateau budget may be below the critical rank before saturation, and an initial expected corank can be needed for no delay at the first plateau width. See [QUADRATIC_SHORT_THIRD.md](QUADRATIC_SHORT_THIRD.md) for a critical-rank consequence. Unrestricted H3 and Lean verification are not claimed.
