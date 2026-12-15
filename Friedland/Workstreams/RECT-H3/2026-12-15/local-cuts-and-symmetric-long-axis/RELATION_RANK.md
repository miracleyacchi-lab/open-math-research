# Radial compression by relation rank, not by number of labels

This is a necessary-condition paper, not a claim of unrestricted H3. Base f365461f461b6ee9371d49c8a32fa70b0e8183e0, paths under Friedland/Workstreams/RECT-H3/2026-12-15. The short and long independence arguments are from contact-planes-and-global-negative-peeling/CONTACT_PLANES.md and linear-50-and-global-negative-packets/LONG_RADIAL.md. The earlier radial argument in bounded-gale-closure-and-extended-negative-routing/EXACT_RADIAL_KERNEL.md used \(p<c\) and bounded old support rank by the selected count. Here a first variation works directly on any equivariant space, at **all** \(p\). The compressed rank bound uses the scalar nullity and tests the whole label set, not just old labels.

Work over \(\mathbb C\), at a general point of an irreducible family dominating generic pairs and equivariant for all label permutations. The generic defect bundle is one example. Write \(N=ab,\ L=a+b-2,\ r=R,\ E=N-r,\ R_i=x_i\otimes y_i,\ W^*=(A\otimes B)/\langle R_i\rangle\). The \(R_i\) are independent. In this quotient \(U_i=K_i^\perp\) is the image of the projective pair tangent, of dimension \(L\); this follows by projecting the other \(r-1\) generic pairs to the own-pair quotient since \(E\ge L\) (uniform-high-rank-contact/LIFTS.md). Take any equivariant algebraically varying \(H\)-space \(S\subset W^*\) and put
\[
 Z=S^\perp\subset W,\qquad y=\dim Z=E-H,\qquad
 B_i=S\cap U_i,\quad M=\dim B_i,\quad
 w=L-M,\quad Z_i=Z\cap K_i,\quad s_*=y-w .
\]
Here \(B_i,w\) are local to this note. Suppose \(M,s_*>0\); \(w>0\) follows since otherwise every element of \(Z\) kills all marks separately. Let \(n_1,n_2\) denote the dimensions of the two pair-velocity projections of \(B_i\). In particular one may always use \(S=P^\perp\) (then \(H=E-p,\ M=m+j,\ y=p\)), or use \(S=\sum J_i\) with the **actual** \(M\), not a presumed value. The latter contains \(J_i\), and \(Z\supseteq P\) so \(s_*\ge s\); it has \(M=m+j\) if \(p<c\) or \(s\ge2\) by uniform-high-rank-contact/LIFTS.md and non-equality-routing-and-bounded-obstructions/CONTACT_REFINEMENTS.md.

## Scalar cut and automatic lift of coefficients

If \(t\le a-n_1,\ t\le b-n_2,\ t\le r\), then
\[
                     tM-H\le \max(0,f(t)-E).                     \tag{1}
\]
Indeed the selected lifted \(B_i\)'s are independent modulo the selected radials. For each projected velocity subspace among \(t\) labels, the other \(t-1\) corresponding factors span a subspace disjoint from it modulo the own line: some such subset exists by taking a basis of other factors modulo that line and using the rank of the projection to the quotient by the velocity subspace; symmetry gives every fixed subset on the generic open. Projecting a relation modulo the selected first factors and using independence of selected second factors forces every first velocity zero. Transposition handles the rest. Modulo the full selected affine tangents the remaining radials become generic products in \((a-t)\times(b-t)\), of rank \(\min(r-t,(a-t)(b-t))\). Thus the loss among these selected lifts is at most \((r-t-(a-t)(b-t))_+\), proving (1). In particular \(H\ge tM\) in the canonical range \(f(t)\le E\). This is a direct application of the previous independence argument, not a new general-position theorem.

Take any selected labels \(I\) and any relation \(\sum_{\alpha}G_\alpha\otimes\beta_\alpha=0\) in \(Z\otimes S\) with \(G_\alpha\in Z_{i(\alpha)},\ \beta_\alpha\in B_{i(\alpha)}\) where \(i(\alpha)\in I\), allowing repetitions. Lift each \(\beta_\alpha\) to an actual affine tangent \(X_\alpha\) and write uniquely
\[
       \sum_\alpha G_\alpha\otimes X_\alpha=\sum_j G'_j\otimes R_j.
\]
Then
\[
              G'_j\in Z_j\cap\langle G_\alpha\rangle
                       \qquad(j\notin I).                          \tag{2}
\]
For the span assertion use independence of the radials. For the other assertion extend the relation locally on the constant-rank open of the kernel of \(\bigoplus_{i\in I} Z_i\otimes B_i\to Z\otimes S\), in local moving bases. This is possible for every relation at the generic point. Vary only one old pair \(j\) arbitrarily to first order; dominance in characteristic zero gives such a lift on the smooth submersion open of the family. In a moving basis of \(Z\), identify the first tensor factor with a fixed coordinate space. Differentiate the displayed expansion and contract that factor into the second by the **initial** map \(Z\hookrightarrow(A\otimes B)^*\). Each differentiated selected-form coefficient, in the coordinates just chosen, represents an element of \(Z\) but need not belong to \(Z_i\). Its pairing with \(X_\alpha\) is zero because \(B_i\subset S\). Each derivative of a selected tangent vector lies in the same affine tangent space since the corresponding pair is stationary, and is killed by the initial member of \(Z_i\). Derivatives of the radial coefficients pair to zero with the radials. The only surviving term is \(G'_j(\dot R_j)\), so it vanishes for arbitrary old pair velocity. This proves (2). The proof does not require the original fixed-\(T\) upper shadow bound, or a full-rank hypothesis on \(T\).

## A small simultaneous covering space

Set
\[
  v_0=H-M+1,\qquad
  t_0=\lfloor v_0 y/s_*\rfloor+1,\qquad
  e_0=\lfloor v_0 w/s_*\rfloor+1=t_0-v_0.
\]
Assume \(t_0<r\) and one of:
* \(t_0<a\);
* \(n_1>0,\ 2t_0<b,\ r-t_0\ge b\).

Then there exists a nonzero \(e\)-space \(D\subset W\), \(e\le e_0\), meeting **every** \(K_i\) nontrivially.

Take a single general \(v_0\)-plane \(V\subset S\), with line intersections \(\mathbb C\beta_i=V\cap B_i\). This can be done on the irreducible Grassmann bundle before making any selection. Each line is general in its own \(B_i\) (extend any line to such a plane), so its first velocity is nonzero under the second gate. Let \(v\le v_0\) be the span dimension of all these lines. Any \(v\) of them are independent by permutation symmetry, since some such subset is. Put \(t=\lfloor v y/s_*\rfloor+1\le t_0\); then \(t>v\).

The lifts \(X_i\) for the first \(t\) lines are independent modulo their selected radials in either gate. For the first, use (1)'s independence argument on lines. For the second, let \(L_i'=\langle R_i,X_i\rangle\). The dimension of any sum of \(d\) two-planes depends only on \(d\) and has nonincreasing increments by submodularity. If the first \(t\) planes were not independent, the next increment would be at most one and could not be zero since the span of all radials has dimension \(r>2t\). Thus every outside plane meets the sum in a line. That line is nonradial, since otherwise by symmetry all \(r-t>2t\) outside radials would fit. Each such nonradial representative has row support containing the second mark \(y_i\), by contraction against a functional killing the first mark but not the first velocity. The selected sum has total second support at most \(2t<b\), whereas the outside second marks span, a contradiction.

Now \(ts_*>vy\), hence choose a general nonzero element of the kernel
\[
 (G_1,\ldots,G_t)\in\bigoplus_{i\le t} Z_i
               \longmapsto \sum_{i\le t}G_i\otimes\beta_i .
\]
Every selected \(G_i\) is nonzero by symmetry of this generic kernel choice among the selected labels. This uses the vector bundle on the maximal-rank open and is independent of scalings of the line frames. In the expansion (2) at least one old coefficient is nonzero by selected lift independence, and hence all the old coefficients are nonzero by the same argument on the old labels. Consequently \(D=\langle G_i:i\le t\rangle\) meets every \(K_i\) nontrivially. Crucially, every coordinate row of the \(G_i\)-matrix is a scalar relation on the selected lines, so
\[
                    e=\dim D\le t-v
                      =\lfloor v w/s_*\rfloor+1\le e_0 .
\]
No independence of arbitrary intersections of the \(Z_i\)'s has been used.

## Numerical obstruction

Let \(K=\min\{k\ge1:k(L-k)>r-1,\ k\le a-1\}\), treating an empty set as immediate impossibility. Every nonzero member of every \(K_i\) has matrix rank at least \(K\): use the own-pair quotient and the \(r-1\) other generic products as in bounded-gale-closure-and-extended-negative-routing/PAIRED_KERNEL_CUT.md. Some \(1\le e\le \min(e_0,y)\) must satisfy
\[
                    e(N-e)+(e-1)r\ \ge\ 2Kr.                    \tag{3}
\]
Indeed allow \(e(N-e)\) parameters for the covering space in the full Grassmannian, and at each mark choose an arbitrary projective member of it, of rank at least \(K\), costing \(e-1\) dimensions. Separate singularity costs at least \(2K\) conditions on that pair. These choices dominate all generic pairs, giving (3). This count uses all \(r\) marks and needs no full spark of old coefficient vectors. The same necessary test is automatic with \(e_0=w+1\) and no selection gates by taking a general \((w+1)\)-plane in \(Z\).

For instance, when \(1\le e_0\le K\), \(e_0(N-e_0)+(e_0-1)r<2Kr\) suffices to contradict the cut, since the left side increases up to \(K\). This is an obstruction filter, not a full solution of the residual negative budgets. Nonzero tangent minors and integer-grid interpolation follow only when all hypothetical defect branches have actually been excluded.
