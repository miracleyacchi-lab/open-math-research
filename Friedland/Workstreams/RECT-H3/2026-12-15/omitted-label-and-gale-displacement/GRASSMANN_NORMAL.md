# A Grassmann normal-space test with an actual infinite-family consequence

Let \(T_i=\widehat U_i\) and use the notation of OMITTED_IDENTITY. Assume \(U_i\) is the full \(L\)-dimensional projective pair tangent image (as in the stated H3 regime). Let a generic family of \(r\) actual marked pairs admit an \(e\)-plane \(\Lambda\subset W\) with \(s_i=\dim(\Lambda\cap K_i)\ge1\) at every label. Assume \(e\) independent witness forms \(G_i\in\Lambda\cap K_i\) can be found at \(e\) distinct labels. Let \(K_0\) be the same generic minimum nonzero matrix rank in each \(K_i\) as in OMITTED_IDENTITY. Then
\[
 e(N-e)\ \ge\ e(L+1)+(r-e)(2K_0-e+2).                          \tag{N}
\]
No extra auxiliary submersion is assumed here.

Take an irreducible incidence component of the **pairs and the plane \(\Lambda\)** that dominates the pairs, and work at its general smooth point with both projections of constant rank. In a smooth local fiber over \(\Lambda\), let \(h_i\) be the rank of its projection to the \(i\)th pair. Its dimension is at most \(\sum h_i\), so the image in the Grassmannian has dimension at least \(\sum(L-h_i)\). Its tangent annihilator is a subspace of \(\Lambda\otimes\Lambda^\perp\subset\Lambda\otimes V_0\), the natural dual of \(\operatorname{Hom}(\Lambda,V_0^*/\Lambda)\). It contains all \((\Lambda\cap K_i)\otimes R_i\), by differentiating the incidence pairing with \(R_i\) and using pair-singularity of those forms. These spaces contribute \(\sum s_i\) independent dimensions since the radials are independent.

Along the fixed-\(\Lambda\) fiber the same normal vectors live in the same Grassmannian tangent annihilator at the smooth image value of \(\Lambda\). Differentiate them using the locally constant intersections \(\Lambda\cap K_i\). Modulo the radial span this gives \(G_i\otimes dR_i\) in every direction of the \(i\)th pair projection of the fiber. Since the \(e\) selected \(G_i\) are independent, and the \(L\)-dimensional projective tangent at each label injects into \(W^*\), this adds at least \(\sum_{i\in I}h_i\) independent normal dimensions modulo all radial tensors.

Finally put \(w_i=e-s_i\). Varying a pair in the fixed-\(\Lambda\) fiber, its velocity lies in \(B_i'=U_i\cap\Lambda^\perp\), of codimension \(w_i\), and differentiating the singularity equations for \(G_i\in\Lambda\cap K_i\) puts the velocity in the radical of the Hessian of \(G_i\) restricted to \(B_i'\). Indeed \(G_i\) extends inside that intersection, and its derivative remains in the fixed \(\Lambda\), hence annihilates \(B_i'\); the derivative of the remaining pairing is exactly the Hessian. The Hessian on a full pair velocity space has rank \(2\operatorname{rank}G_i\); restriction to a subspace of codimension \(w_i\) loses at most \(2w_i\). Consequently
\[
 s_i+L-h_i\ge s_i+w_i+2(K_0-w_i)=2K_0-e+2s_i.
\]
For \(i\in I\) the additional \(h_i\) normal dimensions allow the sharper \(s_i+L\ge L+1\). Summing the Grassmann tangent and normal dimensions proves (N).

## Application to the compressed contact relations

Under (A) in OMITTED_IDENTITY, take a general nonzero admissible relation. Its omitted \(G_j'\) and its selected \(G_{i,\alpha}\) have the **same span**: any linear functional killing the former makes the lifted tensor identity a scalar combination of selected lifts in the selected radial span. Lift independence forces every selected coefficient under that functional to be zero; the reverse containment follows from expanding the relation in the independent radials. Every selected block has a nonzero coefficient generically, by equivariance among selected blocks, and each omitted coefficient is nonzero by old-label symmetry. Thus the \(e\)-plane spanning the coefficients meets all \(K_i\), and \(e\) independent witnesses come from distinct omitted marks. Its existence is generic on an irreducible constant-rank family dominating pairs. Apply (N) with \(1\le e\le\min(q_0,r-t)\). This argument uses actual relation weights and no independence model for the \(Z_i\).

## A genuinely unbounded thin-contact exclusion

Consider \(a=12,\ b=52n,\ c=117n,\ n\ge10\). Then
\[
 L=52n+10,\quad r=432n-25,\quad E=192n+25,\quad \sigma=95n-250,\quad K_0=9.
\]
These are strict formats with canonical \(t=3\) and \(E>3L\). (This canonical index is not the selected mark count below.) They do not meet the new even-divisible condition because \(r\equiv5\bmod6\).

The hypotheses of a generic defect imply \(m\ge1\). Using the movement inequality for \(p<c\), or the vertical/contact bound for \(p=c\), as in CONTACT_PLANES, yields
\[
 (c-L+m)H\le rm-\nu-\sigma.
\]
For \(p<c\), start from \((c-w)(H-m)+\nu+\sigma\le(r-c)m\). For \(p=c\), start with \((c-w)H\le rm-\nu-\sigma\). In both cases use \(w\le L-m\). Thus for \(m=1,2,3\) respectively, \(H\le5,12,18\); exact comparisons follow by clearing the displayed positive denominator (also checked in the replay).

Use \(S=\sum J_i\) in OMITTED_IDENTITY, so \(M_0\ge m\), \(z=E-H\), and \(w_Z\le L-m\). Select **nine** labels and \(M=m\), for which the short lift gate \(9\le a-M\) holds. Then \(q_0\le3,5,8\) respectively, directly by comparing \(9m(L-m)/(E-H)\) against those integers. Also \(9m-H_0\ge9m-H\ge4,6,9\), so (A) holds. The left side of (N) minus its right side is increasing for \(1\le e\le8\), and at \(e=8\) is \(-608n+244<0\). This contradiction excludes every \(m\le3\) defect in the family. **It does not prove H3 there for \(m\ge4\).** It is an illustrative downstream use of the new rank principle, not what justifies the general principle.
