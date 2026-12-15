# Full mixed radical on the enlarged space and rectangular cuts (M)

Use complex generic defect notation from uniform-high-rank-contact/{LIFTS,PROOF}.md, non-equality-routing-and-bounded-obstructions/{CONTACT_REFINEMENTS,DUAL_SUBMERSION}.md and all-c-coverage-and-mixed-hessian/MIXED_HESSIAN.md at f365461f461b6ee9371d49c8a32fa70b0e8183e0, under Friedland/Workstreams/RECT-H3/2026-12-15. Put \(A=a-1,\ B=b-1,\ R_0=r-1,\ d=AB-R_0=E-L\). The own-pair quotients have dimensions \(A,B\), and \(\pi_1,\pi_2\) denote the projective pair-velocity projections. At the generic incidence point set \(P=\operatorname{im}T,\ p=\dim P,\ P_i=P\cap K_i,\ s=\dim P_i,\ w=p-s,\ F_i=Tz_i,\ k=\operatorname{rank}F_i\). Write \(B_i=K_i^\perp\cap P^\perp,\ J_i=\operatorname{rad}(H_{F_i}|_{B_i}),\ m=\dim J_i,\ j=\dim B_i-m,\ S=\sum J_i,\ H=\dim S\). Take \(Z=P\) when \(p<c\) or \(s=1\), otherwise \(Z=S^\perp\subset W\). Put \(D=E-\dim Z\), hence \(D=H\) except possibly when \(p=c,s=1\). The derivative images of \(Z\) and \(P\) agree at every mark by the shadow improvement \(\sum B_i=S\) in the enlarged case. Thus \(Z_i=K_i\cap Z\) has dimension \(g=d-D+m+j\).

**Strengthening.** Every \(G\in Z_i\) satisfies
\[
       H_G(J_i,B_i)=0,\qquad \operatorname{rank}G\le k .
\]
In particular the common radical of all these restricted Hessians equals \(J_i\), and the maximum matrix rank in \(Z_i\) is exactly \(k\). This does not assert bounded rank for all of \(P\) or \(Z\).

For \(Z=P\) use the common radical theorem. The rank statement follows by perturbing \(z_i\) to realize \(F_i+\epsilon G\), with the other data unchanged; apply the minors as polynomials in \(\epsilon\). In the enlarged case \(p=c,\ s\ge2\), choose a basis of \(P\) containing \(F_i\) and an independent \(G_0\in P_i\). Replace \(G_0\) by \(G_0+\epsilon G\), **keeping \(F_i\) fixed**. The resulting \(P'\subset Z\) has the same derivative images as \(P\) at all marks, by openness and the image bound from \(Z\). Thus all \(B_j\) are unchanged. Compose \(T\) with the basis change into \(P'\). Lift each other \(F_j\) locally to a section of \(P'\cap K_j\) by constant rank and recover the third factors by the inverse isomorphism from \(P'\) to the third space. These are genuine incidence points staying in the generic open near zero. At label \(i\) the radical remains \(J_i\) because both \(F_i\) and \(B_i\) are unchanged. Apply the common radical theorem to \(G_0+\epsilon G\) and subtract the value at zero. Separately replace \(F_i\) by \(F_i+\epsilon G\) in the original basis, using the same lifts at the other labels. The rank is \(k\) near zero; polynomial minors give the claim for \(G\).

**Axis cuts.** Write \(n_\alpha=\dim\pi_\alpha J_i,\ l_\alpha=\dim\pi_\alpha B_i\). Use any of the following pairs \((U,V)\) of dimension bounds on the first and second axes:
\[
 (l_1,m-n_1),\quad (n_1,m+j-l_1),\quad
 (m-n_2,l_2),\quad (m+j-l_2,n_2),\quad
 (A-k,B-k).
\]
For integers \(1\le x\le U,\ 1\le y\le V,\ 1\le e\le\min(R_0,xy-D+m+j)\) such that
\[
 K_0=\min\{q\ge1:q(L-q)>R_0\},\qquad
 2K_0(R_0-e+1)>eAB+(e-1)R_0,
\]
one necessarily has
\[
                     e g\le x(A-U)+y(B-V).
\]
The assertion is vacuous if no such \(e\) exists. Generic defect implies \(d\ge1\), so \(K_0\) exists.

Indeed the first four rectangles are killed by every \(G\in Z_i\) by pairing a pure arm of one plane with the projection of the other in the strengthened vanishing. For the fifth, the whole pencil \(F_i+\epsilon G\) has rank at most \(k\), so \(G\) vanishes on the product of the left and right kernels of \(F_i\) in the own-pair quotients. This follows by differentiating a minor bordering an invertible \(k\)-block. Take arbitrary general \(x,y\)-subspaces in the stated axis spaces. The product has dimension \(xy\) and intersects the span of the \(R_0\) generic projected old products in dimension \(l\ge xy-d+g\), by annihilation. Choose a general \(e\)-plane of the intersection coefficients. Every \(e\) old columns are independent by permutation symmetry fixing \(i\), since some are, and the auxiliary Grassmann bundles on the constant-rank open are irreducible. Imposing the \(e\) sums modulo the product costs \(e(AB-xy)\) independent equations by the uniform old submersion in the stated sizes. Passing to Grassmann charts costs no differential image because row changes vanish modulo the product at a solution. The ambient auxiliary parameter cost is \(x(A-x)+y(B-y)+e(R_0-e)\); the fiber over projected old pairs contains the choices of dimensions \(x(U-x)+y(V-y)+e(l-e)\) at the generic witness. Dominance yields \(e(AB-xy)\le x(A-U)+y(B-V)+e(R_0-l)\), giving the claim.

This uses no numerical gate on the enlarged radical theorem itself. The cuts are necessary conditions, not a proof of the absence of every noncontained defect.
