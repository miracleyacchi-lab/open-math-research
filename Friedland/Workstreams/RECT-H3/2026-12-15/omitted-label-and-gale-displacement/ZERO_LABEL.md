# A pencil of genuine dependencies with a moving zero label

**M — Necessary geometric conditions, not unrestricted H3.** Work at the generic complex point with the notation of uniform-high-rank-contact/LIFTS.md and non-equality-routing-and-bounded-obstructions/CONTACT_REFINEMENTS.md. All paths here are under Friedland/Workstreams/RECT-H3/2026-12-15 at f365461f461b6ee9371d49c8a32fa70b0e8183e0. Thus \(r=c+h,\ E=ab-r,\ \nu>0,\ \sigma=rL-cE\). Choose an arbitrary general Gale row basis \(\Gamma\in\mathbb C^{h\times r}\) with columns \(\gamma_i\), so its rows are relations among the third marks. These matrices range over a dense open in the full matrix space, by choosing the third marks and the row basis freely. Do not identify \(h\) with \(H=\dim S\) for \(S=\sum J_i\).

Let \(\mathcal T\subset\mathrm{Hom}(\mathbb C^h,S)\) represent the projected **actual** tangent dependencies: the \(i\)-th velocity is \(B\gamma_i\). This representation is injective since \(\Gamma\) has full row rank; the missing radial coefficients are uniquely recovered by independence of the radials. By LIFTS, \(\dim\mathcal T=\nu+\sigma\) and \(B\gamma_i\in J_i\). Put
\[
 u=\dim\{B\gamma_i:B\in\mathcal T\}\le m .
\]
This is the true evaluation dimension, **not** the symbol \(u\) in CONTACT_REFINEMENTS. It is constant over labels and positive by symmetry. Suppose \(\nu+\sigma>u\). Write \(q_0\) for the rank of a general nonzero \(B\in\mathcal T\) subject to \(B\gamma_i=0\); it is independent of the chosen label. Then \(1\le q_0\le\min(h-1,H)\).

**Theorem.** There exist integers \(2\le n\le u+1\), \(q_0\le e\le\min(H,nq_0)\) such that
\[
 r(q_0-n+1)\le n q_0(h+e-q_0)-e^2-n^2+1. \tag{1}
\]
In particular, when \(q_0\ge2\),
\[
 r(q_0-u)\le (u+1)q_0(h-q_0)
 +\lfloor (u+1)^2q_0^2/4\rfloor-(u+1)^2+1. \tag{2}
\]
There is no assumption on the right Gale rank \(p\), on \(E/L\), or on genericity of the actual projected tangent directions.

**Proof.** Choose a general \((u+1)\)-space in \(\mathcal T\). Evaluation at each mark has a one-dimensional kernel in this space, corresponding to a point \(w_i\in\mathbb P^u\). For each fixed \(i\) this line is general in the kernel of evaluation on the whole \(\mathcal T\), by the Grassmannian choice (extend any line by \(u\) evaluation-independent lifts). Thus the associated maps all have rank \(q_0\). Restrict the coefficient space to the vector span of the \(w_i\), of dimension \(n\); it cannot be a line, since a single nonzero map cannot vanish at every column. Every \(n\) of these points are independent by permutation symmetry on the irreducible bundle of choices: some \(n\) are, hence each prescribed \(n\)-subset is on a dense open. Indeed \(n+1\le r\): \(u\le m=L-(p-s)-j\le L-1\) since if \(p=s\) every form in \(P\) kills all first marks and is zero. Also \(r>L\) because \(b(ab-L)-L^2=(a-2)(b^2-3b-a+2)>0\) and \(c>b\).

Use the first \(n+1\) points as a projective frame. In this basis let \(B_j\), \(1\le j\le n\), be the maps at the first \(n\) points, and let \(e\) be the dimension of the joint span of their images. Forget the embedding of this span into \(S\), and choose coordinates on it: each \(B_j\) is an \(e\times h\) matrix of rank \(q_0\). The equations retained are only
\[
 \Big(\sum_j w_{ij}B_j\Big)\gamma_i=0,\qquad
 \operatorname{rank}\Big(\sum_j w_{ij}B_j\Big)=q_0 .
\]
The \(n\) matrices cost at most \(nq_0(h+e-q_0)-e^2\) parameters, since simultaneous left multiplication by \({\rm GL}_e\) acts freely on the full joint-image locus. Equivalently, choose \(e\) independent columns of their concatenation and normalize them to the identity; finitely many choices suffice. The frame is fixed, leaving at most \((r-n-1)(n-1)\) free coefficient parameters. For each such choice the \(\gamma_i\) cost exactly \(h-q_0\) dimensions apiece before restricting to full row rank. Dominance over the general \(\Gamma\) gives (1). Completing the square in \(e\), then using monotonicity in \(n\) for \(q_0\ge2\), proves (2).

**Lower bounds and consequence.** For every \(1\le t\le a-1\) with \(t(L-t+1)\le E\), \(q_0\ge t\). Apply the interpolation argument of CONTACT_REFINEMENTS to the labels other than the zero mark: they span the full \(q_0\)-image and are full spark by permutations fixing that mark. If \(q_0<t\), every selected \(t\) among these marks gives a relation using any prescribed selected label. The projective velocities then have first and second components inside the corresponding selected spans by the radial intersection calculation there, hence vanish by intersecting over the choices. Only \(a\) other labels are needed for this last intersection; \(r-1\ge a\) follows from \(r>c>b\). This contradicts the nonzero map.

If \(r>5L+11\) and \(E>L\), one also has \(q_0\ge2\). Otherwise the image line lies in every \(K_j^\perp\) away from the zero mark. By symmetry \(\dim\sum_{j\in I} K_j\) depends only on \(|I|\) and has nonincreasing successive increments by submodularity. The last increment must be zero, as otherwise the total dimension is at least \((E-L)+r-1>E\). Thus the line belongs to all the projected tangents, contrary to diagonal-threshold-and-larger-defect-free-band/COMMON_TANGENT.md.

For \(u=1\), (1) implies \(q_0(c-h+q_0)\le r-3\). Hence if \(q_0\ge2\) by either lower bound above and \(c>3h-7\), **every** defect with \(\nu+\sigma\ge2\) has \(u\ge2\), in particular \(m\ge2\). Indeed \(2(c-h+2)>r-3\), and the left side increases for \(q_0\ge2\) in the nonvacuous range \(h\ge3\). This conclusion requires neither \(p\) nor genericity of the pair velocities inside the contact radicals.

**O.** The incidence is necessary only. It does not exclude the branch \(\nu+\sigma\le u\) or all higher evaluation dimensions. No finite check of these inequalities is a tensor rank proof.
