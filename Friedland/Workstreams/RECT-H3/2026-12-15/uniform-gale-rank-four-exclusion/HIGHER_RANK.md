# All-rank strengthening: exact lift space and a larger second-order radical

This is a necessary higher-rank condition, not a proof of absence of rank five or larger. We use [the genuine Gale setup and its second-order identity](../uniform-gale-low-rank-reduction/SECOND_ORDER.md). Denote the generic kernel nullity by \(\nu>0\), the span of the general labelled \(F_i\) by \(P\) of dimension \(p\), and the span of the components of a general left relation by \(Q\) of dimension \(q\). Let
\[
P_i=P\cap K_i,\quad Q_i=Q\cap K_i^\perp,\quad
s=\dim P_i,\quad s'=\dim Q_i,\quad
B_i=K_i^\perp\cap P^\perp.
\]
The dimensions \(s,s'\) do not depend on \(i\) at a general point by label symmetry. \(F_i\in P_i\), \(\beta_i\in Q_i\) are nonzero, and \(P\perp Q\) by the first-derivative result. Regard the \(B_i\) as subspaces of \((W/P)^*\).

## Exact lift-space identity

For a general point of the constant-rank kernel bundle let
\[
\mathcal X=\{X\in\textstyle\bigoplus_iK_i:\Gamma X\in P^h\}.
\]
Its dimension is \(\nu+hp\), since each of \(P^h\) is in the image by differentiating the actual Gale equations. Each \(X\in\mathcal X\) defines one linear map \(U:P\to W/P\) with \(X_i\bmod P=U(F_i)\); moreover
\[
 U(P_i)\subset (K_i+P)/P\quad\text{for every }i.                 \tag{1}
\]
To prove this choose a coefficient perturbation \(\dot\Gamma\) with \(-\dot\Gamma F=\Gamma X\). Continue \(F\) in the constant-rank right kernel over this \(\Gamma\) path, and add a section of the right-kernel bundle, vanishing at the starting point, to adjust its first derivative to exactly \(X\). Then \(U\) is the derivative of the moving span of the \(F_i\). The rank of this span and its intersection dimensions with all fixed \(K_i\) remain constant in a neighborhood of the generic starting tuple: the relevant maximal ranks at the starting point persist by their minors on the generic kernel bundle. A vector of \(P_i\) therefore extends along the path in \(P\cap K_i\); differentiating it gives (1). This uses variations in Γ only, so the actual pair configuration and \(K_i\) stay fixed.

Conversely, any \(U\) satisfying just \(U(F_i)\in(K_i+P)/P\) lifts to some \(X_i\in K_i\) independently at each label. Such an array lies in \(\mathcal X\), since mod \(P\) its Gale image is \(U(\Gamma F)=0\). Pairing \(U\) with \(F_i\otimes B_i\) gives exactly these constraints. Thus the two systems of linear constraints on \(U\), testing just \(F_i\) or all of \(P_i\) against \(B_i\), are identical. The kernel of \(\mathcal X\to \operatorname{Hom}(P,W/P)\) is \(\prod_i P_i\) of dimension \(rs\). Dualizing gives the exact statement
\[
\operatorname{span}_i(F_i\otimes B_i)=\operatorname{span}_i(P_i\otimes B_i),\qquad
\dim\operatorname{span}_i(F_i\otimes B_i)=p(E-p)-(\nu+hp-rs).
\]
In particular the formula is for the actual \(P_i\) and \(B_i\), not a generic-position model of independently chosen subspaces.

## Improved second-order radical and numerical bound

For a lift \(X\) of \(V\in P^h\), the earlier second-order identity defines an alternating form on \(Q\otimes P\) whose value against \(b\otimes u\) is evaluation of \(S_V(u)\) on \(b\). By (1), composing \(U\) with \(W/P\to Q^*\) gives \(S_V\) and annihilates \(P_i\otimes Q_i\). Thus the radical contains \(\sum_i P_i\otimes Q_i\), not just the single labelled tensors.

Choose \(p-s\) labels with \(F_j\) spanning a subspace \(A_0\subset P\) of dimension \(p-s\). For each other \(i\), their images in \(P/P_i\) are independent: some \(p-s\) other labels must span this quotient since the labels other than \(i\) already span \(P\), and label permutations fixing \(i\) make every such selection independent at the general point. Hence each other \(P_i\) projects bijectively to \(P/A_0\). In the quotient by \(A_0\otimes Q\) the sum of their tensors consequently spans \((P/A_0)\otimes Q\): their \(Q_i\) contain the \(\beta_i\), and the outside labels span \(Q\), since there are \(r-p+s\ge q\) of them and the general \(\beta_i\) are full spark in \(Q\). The selected labels already contribute the direct sum of \(\mathbb C F_j\otimes Q_j\), dimension \((p-s)s'\). Thus the radical has dimension at least \(sq+(p-s)s'\), and the even-rank bound improves to
\[
\operatorname{rank}(V\mapsto S_V)\le 2\left\lfloor\frac{(p-s)(q-s')}{2}\right\rfloor.
\]
In particular the genuine Gale image of \(\bigoplus_i(K_i\cap Q^\perp)\) meets \(P^h\) in at least \(hp-2\lfloor(p-s)(q-s')/2\rfloor\) dimensions. The dimension of the domain of this restriction is at least this number plus \(\nu\), as all of the right kernel lies in it. No high-rank exclusion or official verification follows just from these restrictions.
