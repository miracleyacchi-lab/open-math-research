# Stronger residual movement bounds on a lossless actual-label cut

**M.** In the actual-label cut notation assume \(p<c\) and \(\tau_{w-1}=0\). Choose the \(w-1\) actual labels as in that cut. Set \(R=r-w+1\), \(e=s+1\), and denote the residual space by \(\mathcal D\subset\operatorname{Hom}(S,V_*)\), \(d_*=\dim\mathcal D\), where \(V_*\) is the \(e\)-dimensional span of the full-spark lines \(\ell_i\) on the \(R\) unselected labels. Each \(D\in\mathcal D\) maps \(J_i\) into \(\ell_i\). These assertions follow from the actual-cut proof and not from a generic-position assumption on the contact spaces. The estimates below also apply to imperfect cuts if \(e\) is their actual line rank.

Let \(Q\subset S\) be an equivariantly chosen subspace; this can be the span of a generic true left dependence or the span \(Q_{\rm all}\) of the component values of **all** true left dependencies. Put \(q=\dim Q\), \(\mathcal D_0=\{D\in\mathcal D:D|_Q=0\}\), \(d_0=\dim\mathcal D_0\), and \(\delta_*=d_*-d_0\). If \(d_0>0\), define \(u_0\) to be the dimension of the images of the \(J_i\) under
\[
 S/Q\longrightarrow V_*\otimes\mathcal D_0^*,
 \qquad x\longmapsto (D\mapsto D(x)).
\]
Here image of \(J_i\) means first projecting to \(S/Q\). Then \(u_0\) does not depend on the unselected label, and \(u_0\ge1\): otherwise every \(D\) kills all the unselected \(J_i\), which span \(S\). The images have form \(\ell_i\otimes C_i^0\), \(\dim C_i^0=u_0\). Use \(e-1\) independent \(\ell_i\) to contribute \((e-1)u_0\) independent elements. Quotient by the sum of these lines on the first axis. All the other \(\ell_i\) project nontrivially, and their \(C_i^0\) span \(\mathcal D_0^*\): any \(D\) annihilating all these \(C_i^0\) would kill at least \(R-e+1\ge h+1\) of the \(J_i\), hence \(S\). Thus
\[
 d_0>0\ \Longrightarrow\quad d_0+(e-1)u_0\le H-q.
 \tag{16}
\]
In particular \(d_*\le\delta_*+\max(0,H-q-e+1)\). With the rank-displacement condition \(e(R-2h+e)>R-3\) applied to a generic individual true dependence, \(\delta_*\le1\), which gives
\[
              d_*\le\max(1,H-q-e+2).
 \tag{17}
\]
If the generic individual span rank \(q_{\rm gen}\) is less than \(e\), every \(D\) kills that generic dependence, by the scalar-product code bound \(q_{\rm gen}\ge\delta_*+e-1\) whenever \(\delta_*>0\). The dependence space is linear, so every \(D\) then kills \(Q_{\rm all}\), whose dimension \(q_{\rm all}\) can exceed \(q_{\rm gen}\). Consequently
\[
          q_{\rm gen}<e\quad\Longrightarrow\quad
             d_*\le\max(0,H-q_{\rm all}-e+1).
 \tag{18}
\]

## A test using all true dependencies at once

Continue to assume \(e(R-2h+e)>R-3\). Let \(\mathcal T\) be the true left dependence space and \(\Phi:\mathcal D\times\mathcal T\to\mathbb C^R\) send \((D,\beta)\) to the coefficient word of \(D\beta_i\) in fixed representatives of the lines. For a generic \(\beta\) the linear map \(\Phi(-,\beta)\) has rank at most one by the actual code argument, so this holds for all \(\beta\) by closedness. A linear subspace of maps consisting of rank-at-most-one maps has either one common image line or one common kernel hyperplane (with the zero case understood). Indeed the sum of two rank-one maps has rank two when both their image vectors and their linear functionals are independent. If a pair has independent image vectors it must have proportional functionals, and comparison with both forces every nonzero map's functional to be proportional to theirs. If no such pair exists the image is common.

In the common-kernel case, the rank \(\delta_{\rm all}\) of the restriction \(\mathcal D\to\operatorname{Hom}(Q_{\rm all},V_*)\) is at most one. In the common-image case, write \(\Phi(D,\beta)=\varphi_\beta(D)z\) for one word \(z\). If nonzero, its entries are all nonzero by label symmetry on the generic family (the space of all words is an intrinsic equivariant line, unaffected in its supports by changes of representatives). The linear functionals \(\varphi_\beta\) span a \(\delta_{\rm all}\)-plane. The evaluation map \(Q_{\rm all}\to V_*\otimes\mathcal D^*\) takes the component values \(\beta_i\) to \(z_i \ell_i\otimes\varphi_\beta\), and these span \(V_*\otimes\langle\varphi_\beta\rangle\) by letting \(i\) and \(\beta\) vary. Thus \(e\delta_{\rm all}\le q_{\rm all}\). Combining with (16) yields
\[
 d_*\le \max(1,\lfloor q_{\rm all}/e\rfloor)
                 +\max(0,H-q_{\rm all}-e+1).                 \tag{19}
\]
For example \(H<2e\) forces \(d_*\le1\) when \(q_{\rm all}\ge H-e+1\), and forces \(d_*=0\) in that regime if also \(q_{\rm gen}<e\).

Since \(d_U\le(w-1)(H-m-\Delta)+d_*\), any of (17)–(19) is a replacement for the old last-evaluation bound \(d_*\le H-m-\Delta\). None of these bounds alone excludes all hypothetical zero-increment defects.
