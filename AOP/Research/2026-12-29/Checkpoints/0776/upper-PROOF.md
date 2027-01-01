# A true shifted upper-critical and all-rank family at growing even width gap

Mathematical result, not Lean. Consumes the actual bilateral point setup/open-kernel lifting from aop-fourfactor-bilateral-all-gap-20270101 and the q-shared-spare genuine lower theorem from aop-fourfactor-shifted-critical-floor-20270101. We prove the true shifted UPPER critical rank here (not the older upper bound \(2b+k-1\)). No priority claim.

## Theorem and critical arithmetic

For every integer m≥3, put k=2m and \(b=m(m+1)\). Then all secant dimensions of format (2,2,b,b+k) have their expected values. Thus the gap k grows as \(\sim2\sqrt b\), simultaneously with both widths, beyond the near-diagonal regime \(k^2-1<S\).

Indeed set \(N=4b(b+k)\), \(S=2b+k+1=2m^2+4m+1\), \(D=k^2-1=4m^2-1\). We have \(S<D<2S\) for m≥3, by subtracting explicitly. As \(N/S=2b+k-1-D/S\), the true upper critical rank is \(r_+=2b+k-2\) and the true lower is \(r_-=2b+k-3\); the fraction is not integral. The lower theorem with q=2 shared spare directions and x=m−2,y=m−1 proves r_- independent. Its group counts are m−1 and m:
* for n=m, b is divisible and L=m+1 gives \(T(m-1,2)=m+1\);
* for n=m−1, when m=3 there is no remainder and L=6. When m≥4, \(b=(m-1)(m+2)+2\), and the residue loss is at most 2, so at least m regular clusters remain and \(T(m-2,2)=m\).
Thus the exact lower gate in the prior theorem holds for every m≥3. We prove fullness at r_+ below, settling all ranks in this family.

## Actual upper setup: bilateral stars and full temporal receiver span

Use the bilateral independent-parameter space with one shared spare, x=y=m−1 (so \(k=x+y+2=2m\)); total point count \(2b+x+y=r_+\). All C labels and motion types are those of the prior bilateral proof. Namely \(H=\langle g_0,g_*\rangle\oplus H_L\oplus H_R\), ordinary left C marks f_i, right f_i+h_i with raw H components independent, stars \(h_l^X=g_l^X+l g_*\). Left/right ordinary slopes \(s_i,t_i\) are independent parameters, their B coordinates are e_i, left/right ordinary D-motion rates independent, and each star stationary with independent W entries and star slopes. The same open-parameter approach proves the rank condition for each receiving block separately and then takes their intersection.

Fix the left receiver, right source for its rank witness. Write y=m−1. Use exactly m+1 regular clusters, one point per group G=1,…,m in each, with \(t_i=z_H+\delta a_i\) and \(s_i=\varepsilon t_i\) (ε≠0,1), local a_i distinct within the cluster and all centers z_H distinct nonzero. The source group marks \(d_G^R=g_G^R\) for G≤y and d_m=0, source v_l(G) the Vandermonde hyperplane \(V_{\rm src}\) in K^m, source group motion rates λ_G distinct nonzero. Use source star slopes T_l distinct nonzero and avoiding all centers. For receiver B-star entries, choose an arbitrary independent basis \(v_l^{\rm rec}(G)\) of a generic hyperplane \(V_{\rm rec}\subset K^m\); require the images of the source vectors v_1 and v_y in \(K^m/V_{\rm rec}\) both be nonzero, and require that \(\lambda V_{\rm src}\) project nontrivially to that quotient. These are simultaneous nonempty open conditions on a hyperplane choice, since v_1,v_y are nonzero and λ V_src has positive dimension. Receiver W-mark independence follows by comparing slopes in at least two distinct regular clusters per group and the independence of its v_l group columns. Source star W marks and all C marks are independent by the same arguments.

For this one-side rank witness take receiver star slopes S_l=0 (distinctness will be restored by perturbation once the rank minor is proved). After applying the source ordinary exterior columns to the receiver's core-form parametrization, use the exact β variables \((\beta_i(g_h^R),\xi_i=\beta_i(g_*))\) of formula (B) in the bilateral proof. On each cluster choose the projected source ordinary h_i spare coefficient \(A_0(z)+A_G(z)\) where A_m=0 and the \(A_l\) will be given shortly; this is always possible with the independent raw H-component variables. On that cluster change to \(U_{i,l}=\beta_i(g_l^R)+A_l(z)\xi_i\). As in the prior proof, rescale the true source-ordinary kernel derivative rows by δ/((1−ε)(t_j−T_l)) and pass to their coefficient limit. They decouple by clusters, have the full base-coordinate rank by the deleted-group Vandermonde matrix and the affine-basis group differences, and vanish on the regular ξ directions. Thus the ordinary derivative rows alone span the full dual of the U-coordinate space at this limit. It remains to make the core-star receiver equations, source star-exterior radial equations and source star-kernel derivative rows span EVERY regular ξ direction together. Their exact coefficient formulas from the bilateral proof are:
\[
 \begin{array}{ll}
 (L):& v_l^{\rm rec}(G)(S_l/z-\varepsilon)\ f(z),\quad f=1,A_0,A_1,\dots,A_y,\\
 (S):& \lambda_G v_h(G)(l-A_l(z))/(z-T_l),\\
 (R):& v_l(G)(T_l/z-\varepsilon)(l-A_l(z)).
 \end{array}
\]
These are actual conditions on the receiver conormal and derivatives of genuine central kernel relations. Independence of exterior columns is *not* needed for the present upper-bound lifting; the exhibited relation images suffice through the cokernel.

Set
\[
 G_l(z)=z^{l-1},\ A_l(z)=l-(z-T_l)G_l(z),\ A_0(z)=z^{y+1}.
\]
Let \(E=K^{m+1}\) be all temporal evaluation vectors on the m+1=y+2 centers. Since A_l has degree l and nonzero highest coefficient, \(1,A_1,\ldots,A_y,A_0\) is a full polynomial basis up to degree y+1. Its evaluation span is all E. Thus with S_l=0 the (L) rows span the entire \(V_{\rm rec}\otimes E\). The (S) rows span \(\lambda V_{\rm src}\otimes C\), where \(C=\langle z^0,\dots,z^{y-1}\rangle\) as temporal evaluation vectors. After taking the quotient by \(V_{\rm rec}\otimes E\), these rows fill the one-dimensional group quotient tensored with C, because \(\lambda V_{\rm src}\) has nonzero image there.

The source exterior star radial row at l has temporal function
\[
 B_l(z)=(T_l/z-\varepsilon)(z-T_l)z^{l-1}.
\]
For l=y≥2 this is a polynomial of degree y with leading coefficient \(-\varepsilon\ne0\), so its image modulo C is a nonzero multiple of the degree-y monomial. For l=1, since y≥2, its image modulo C is \(-T_1^2/z\). The degree-y monomial and z^{-1} are independent modulo C on the y+2 nonzero distinct centers: a polynomial of degree ≤y cannot agree with z^{-1} at so many distinct points (multiply by z to get a nonzero polynomial of degree at most y+1 with y+2 roots). Thus C together with these two temporal functions spans E. The two source vectors v_y and v_1 each have nonzero image modulo \(V_{\rm rec}\), by choice. Hence their radial rows span the two missing quotient directions, and all rows (L),(S),(R) together span \(K^m\otimes E\), the full dual of the regular ξ variables.

Consequently, including the already full ordinary kernel derivative rows on U, the augmented equations of the receiver conormal plus actual source derivative images have maximal row span at this coefficient limit. A nonzero maximal minor survives actual nonzero δ and generic perturbation making receiver star slopes distinct. Thus in the actual independent parameter space there is a nonempty open on which these equations have full row span, equivalently on which no nonzero receiver conormal annihilates the source-core kernel derivative images. The opposite receiving half has its own identical argument after exchange of labels (ordinary C projection has harmless sign as described in the prior bilateral proof) and independent specializing parameter choices. The two nonempty opens intersect in the same irreducible actual parameter space. The exhibited source-core relation derivatives into the two opposite cokernel blocks jointly have surjective image. The elementary pivot-minor first-order lifting criterion yields full ambient row rank at generic τ. This proves the true upper critical rank r_+.

Together with the lower proof and critical arithmetic above, this is an all-rank theorem through a **genuinely shifted critical-rank regime**. It covers this unbounded simultaneous-growth family; it does not settle all residues in the shifted upper regime or the entire AOP conjecture. No Lean verification.
