# An exact omitted-label identity for variable contact spaces

This argument is about any actual regular family of contact subspaces; it does not assume \(p<c\), full-support equality \(H=E-p\), or the vertical dimension bound. All vector spaces are complex. Work on the generic irreducible pair-and-third-mark base (or an irreducible generically smooth incidence family over it whose pair moves lift freely). Write \(V_0=A\otimes B\), \(R_i=x_i\otimes y_i\), \(\mathcal R=\langle R_i\rangle\), \(W^*=V_0/\mathcal R\). The ambient affine pair tangent is \(\widehat U_i=A\otimes y_i+x_i\otimes B\), and \(U_i\) its image in \(W^*\). Put \(K_i=\widehat U_i^\perp\cap W\), with \(W=\mathcal R^\perp\).

Let \(S\subset W^*\) be a regular subbundle at a generic base point, and \(Z=S^\perp\subset W\). Assume the dimensions of \(Z_i=Z\cap K_i\) are locally constant, as holds on the maximal-rank open of an algebraic family. Equivariance will only be needed for the subsequent generic selection. Selected labels form a set \(I\). Choose any \(\beta_{i,\alpha}\in S\cap U_i\) and lifts \(X_{i,\alpha}\in\widehat U_i\); let \(G_{i,\alpha}\in Z_i\). Suppose
\[
 \sum_{i\in I,\alpha}G_{i,\alpha}\otimes X_{i,\alpha}
       =\sum_{l=1}^r G'_l\otimes R_l .
\]
The radials are independent, so each \(G'_l\in Z\). **Then \(G'_j\in Z_j\) for every omitted label \(j\notin I\).**

To prove the claim, move just pair \(j\) with arbitrary instantaneous velocity and keep all selected pairs fixed. Lift the arc to the generic family when necessary; a generically smooth dominating morphism over \(\mathbb C\) permits such a lift at its general smooth point. Differentiate the moving space \(Z\), not the displayed tensor equation: its derivative is a linear map \(\dot Z:Z\to V_0^*/Z\). Each selected \(G_{i,\alpha}\) extends in the continuously ranked \(Z_i\); its derivative is zero on the stationary \(\widehat U_i\). Thus pairing \(\dot Z\) with the left side gives zero. For each \(G'_l\) extend it just in \(Z\); every extension vanishes on the moving \(R_l\), so \(\langle\dot Z(G'_l), R_l\rangle=-G'_l(\dot R_l)\). The pairing is well-defined because all the second factors in the displayed identity annihilate \(Z\). On its right only \(l=j\) can contribute. Hence \(G'_j(\dot R_j)=0\) for every free pair velocity, and \(G'_j(R_j)=0\) already. This proves the identity for arbitrary \(S\), including the actual contact span \(\sum J_i\) and arbitrary symmetric subfamilies.

## A compressed plane test

Use a generic permutation-equivariant incidence family as in CONTACT_PLANES, so every \(S_i=S\cap U_i\) has a common dimension \(M_0\). Write \(H_S=\dim S\), \(z=\dim Z=E-H_S>0\), and \(w_Z=L-M_0\). Then \(\dim Z_i=z-w_Z\). Choose \(t\) labels and a common general plane \(V\subset S\) of dimension \(H_0=H_S-M_0+M\), where \(1\le M\le M_0\). Its intersections with every \(S_i\) are general \(M\)-planes. Assume the \(n=tM\) lifted directions are independent modulo the selected radials. In particular this follows in the short selection regime of CONTACT_PLANES. Another sufficient criterion, with no restriction \(t<a\), is:
* \(M\le\operatorname{rank}(\pi_1|_{S_i})\), where \(\pi_1\) is first projective velocity;
* \(t(M+1)<\min(b,r-t)\).

For the latter, take \(L_i'\) to be the \((M+1)\)-dimensional span of \(R_i\) and the selected-type lifts at label \(i\), defined at **all** labels before selecting. The \(M\)-plane has injective first projection generically by the first condition. By equivariance the generic dimension of sums over \(t\)-subsets depends only on \(t\). The corresponding rank increments are nonincreasing by submodularity. If the selected sum had dimension below \(t(M+1)\), its intersection with every outside \(L_j'\) would be nonzero. It cannot contain any outside radial: by symmetry it would contain all \(r-t\), contradicting their independence and the second condition. Thus every outside intersection contains a nonradial lifted vector; contraction along a first functional vanishing on \(x_j\) and nonzero on its first velocity shows the row support of the selected sum contains \(y_j\). But that row support has dimension at most \(t(M+1)<\min(b,r-t)\), impossible for the generic outside second factors. This proves the criterion.

Put \(q_0=\lfloor n w_Z/z\rfloor+1\). If
\[
                  n(z-w_Z)>z\,H_0,                                      \tag{A}
\]
then among the scalar relations of the \(n\) lifted directions modulo \(\mathcal R\) there is a \(q_0\)-plane \(\mathcal L\), since \(n-H_0\ge q_0\). In \(Z\otimes\mathcal L\) impose at each coefficient position that the \(Z\)-vector lies in \(Z_i\); at most \(nw_Z\) equations are imposed, less than \(zq_0\). A nonzero admissible relation thus exists. Its actual lifted expansion has some nonzero omitted coefficient by the lift independence, and by the identity above every omitted coefficient belongs to \(Z_j\). Furthermore their span has dimension \(1\le e\le q_0\), because the coefficient array factors through the chosen scalar-relation \(q_0\)-plane (expansion in independent radials is linear in that array). This is the gain over bounding \(e\) by \(n\). At a generic choice all omitted coefficients are nonzero by equivariance under permutations of the omitted marks, using general choices in constant-rank Grassmann and kernel bundles. When an auxiliary submersion is used, their old coefficient array is full spark by the same argument: some \(e\) columns are independent, hence each choice is independent generically.

For example, let \(R_0=r-t\) and \(K_0\) be a lower bound on the nonzero matrix ranks in each \(K_i\). The generic radial constraints in the own-pair quotient give
\[
 K_0=\min\{k\le a-1:k(L-k)>r-1\}
\]
whenever this set is nonempty; if it is empty, \(K_i=0\). Indeed after the own-pair projection a rank-\(\le k\) projective matrix has dimension \(k(L-k)-1\) and each of the \(r-1\) generic decomposable radial evaluations costs one; it cannot survive if the displayed \(k(L-k)\le r-1\).

A coarse projection-incidence bound, not requiring any auxiliary submersion, now yields
\[
           e(N-e)+R_0(e-1)\ \ge\ 2R_0K_0,\qquad N=ab .                    \tag{B}
\]
To verify it allow any ambient \(e\)-dimensional space of bilinear forms (Grassmann dimension \(e(N-e)\)), choose the projective witness line at each omitted label (at most \(e-1\) parameters), and use that its two mark vectors must lie in the two projective matrix kernels, costing at least \(2K_0\) parameters per mark. The omitted pair configuration is still generic, so this incidence must dominate it. With \(\bar q=\min(q_0,R_0)\), (B) is impossible if
\[
                  \bar q(N+R_0-\bar q)<R_0(2K_0+1).
\]
This follows from \(e\le\bar q\le R_0\le N\). Alternatively use the genuine old-label auxiliary differential in DUAL_SUBMERSION with rank parameter \(e\le\bar q\): the coefficient space is a nonzero annihilator, so any applicable old-label sufficient submersion condition contradicts (A). These are necessary contact inequalities, not assertions that their gates always hold. In particular taking \(S=\sum_iJ_i\) is allowed even if \(H_S<E-p\), and \(M_0=\dim(U_i\cap S)\) can exceed \(\dim J_i\).
