# Contact cuts and punctured Gale product codes

**M — Structural necessary conditions.** All inputs below are in Friedland/Workstreams/RECT-H3/2026-12-15 at f365461f461b6ee9371d49c8a32fa70b0e8183e0. Work at a generic defect with \(p<c\). Use uniform-high-rank-contact/{LIFTS,PROOF}.md: \(S=P^\perp=\sum J_i,\ H=\dim S=E-p,\ m=\dim J_i,\ s=\dim P_i,\ w=p-s>0,\ \Delta=(a-1-k)(b-1-k)\), with \(k\) the rank of the general bilinear \(F_i\). Indeed \(w=0\) would make all forms in \(P\) kill all the first marks. Put
\[
 \mathcal U=\{D:S\to P^*:D(J_i)\subseteq W_i=P_i^\perp\ \forall i\},
 \quad d_U=\dim\mathcal U=\nu+hp-rs+rj .
\]
Here \(W_i\) is the annihilator **inside** \(P^*\), of dimension \(w\), distinct from the radial quotient notation. By the exact movement theorem this is the transpose version of the movement space. The image of \(D\mapsto D^tF_i\) has dimension at most \(d_k-s+j=H-m-\Delta\). Any \(h+1\) of the \(J_i\) span \(S\). Let \(M_v=\dim\sum_{i\in I}J_i\) for \(|I|=v\), independent of the subset. By submodularity, \(M_v\ge\min(H,m+v-1)\) for \(v\ge1\).

## Actual-label cut, without numerical gates

Select \(w-1\) labels and put \(A\) equal to their \(F\)-span. Let \(I\) be the \(R=r-w+1\) other labels. Define
\[
 \mathcal D=\{D\in\mathcal U:\mathrm{im}\,D\subset A^\perp\},
 \quad d_*=\dim\mathcal D,\quad
 \ell_i=W_i\cap A^\perp,\quad V_*=\sum_{i\in I}\ell_i,\quad e=\dim V_* .
\]
Every \(\ell_i\) is a line: the chosen \(w-1\) vectors are independent modulo \(P_i\), since the other \(F_j\) span the quotient and permutations fixing \(i\) carry one independent selection to all. The lines are full spark in their span by permutations of the unselected labels. Moreover \(2\le e\le s+1\) because a common line would annihilate all \(F_i\), including the selected ones.

Every nonzero \(D\in\mathcal D\) maps **onto** \(V_*\). Indeed \(D(J_i)\subset\ell_i\) for \(i\in I\), and those \(J_i\) span \(S\). If fewer than \(e\) of these images were nonzero, \(D\) would kill at least \(R-e+1\ge h+1\) of them and vanish. Thus for any nonzero scalar functional on \(V_*\), contraction is injective on \(\mathcal D\). Taking one that annihilates \(e-1\) of the lines yields
\[
 d_U\le (w-1)(H-m-\Delta)+d_*,\qquad d_*\le H-M_{e-1}.        \tag{1}
\]
Also \(d_*\le H-m-\Delta\) by the prior injection with \(w\) labels. These bounds may be combined by taking the minimum.

Let \(Q\subset S\) be the \(q\)-dimensional span of the labels of a general genuine left dependence \(\beta_i\), as in uniform-gale-low-rank-reduction/SECOND_ORDER.md. Put \(\delta_*=\dim\{D|_Q:D\in\mathcal D\}\). The kernel of restriction contracts injectively into \(Q^\perp\subset S^*\), so
\[
 d_*\le H-q+\delta_* .                                       \tag{2}
\]
Choose representatives \(l_i\in\ell_i\) and write \(D\beta_i=c_i(D)l_i\) for \(i\in I\). Let \(C_*\subset\mathbb C^R\) be the code of coefficient vectors \((c_i(D))\), and \(L_*\) the row code of the list \(l_i\). Changes of representatives only introduce inverse column rescalings. Since the \(\beta_i\) on \(I\) span \(Q\), \(\dim C_*=\delta_*\). The coefficient code when nonzero is full spark, because its coordinate ranks are invariant under permutations of \(I\) on the irreducible incidence bundle and one basis exists. The same holds for \(L_*\), of dimension \(e\). We have
\[
 C_* L_* \subseteq \operatorname{row}(\beta_i:i\in I)
                \subseteq \operatorname{row}(\Gamma_i:i\in I)=G_I ,
 \qquad \dim G_I=h .
\]
Products denote coordinatewise product spans. The first inclusion just evaluates linear functionals on \(D\beta_i\). In particular \(\delta_*>0\) forces \(\delta_*+e-1\le q\): the full-spark product lower bound is \(\min(R,\delta_*+e-1)\), by quotienting either tensor factor by the span of a suitable selection of labels as in SECOND_ORDER, and \(q\le h<R\).

If \(\delta_*\ge2\) we obtain two further tests:
\[
         e(R-2h+e)\le R-3,\qquad
         \delta_*(R-2h+\delta_*)\le R-3 .                     \tag{3}
\]
For example choose two generic words in \(C_*\); all entries are nonzero and their coordinatewise ratio \(z\) has pairwise distinct entries by full spark. The product of the first word with \(L_*\) is an \(e\)-plane inside \(G_I\) taken into \(G_I\) by \(\operatorname{diag}(z)\). On a Grassmann chart for \(G_I\), the displacement \(G_I\to\mathbb C^R/G_I\) induced by this diagonal map has matrix
\(\operatorname{diag}(z_{\rm last})M-M\operatorname{diag}(z_{\rm first})\)
for general \((R-h)\times h\) matrix \(M\). It has rank at most \(h-e\). For fixed distinct values all matrix entries are independent scalar multiples of the entries of \(M\); hence this rank condition has codimension \(e(R-2h+e)\) if positive. Fractional linear changes of all the \(z_i\) preserve rank by multiplying rows and columns by nonzero factors, provided there are no poles at these entries. The family of rank loci therefore has at most \(R-3\) parameters: each equivalence class has dimension three, since an ordered triple of distinct entries has trivial stabilizer, and one may use a chart avoiding poles at the other finitely many entries. The incidence must dominate the general chart because puncturing a generic Gale matrix gives a generic matrix. This proves the first test without independent genericity of either code. Exchange the codes to get the second.

In particular \(R>4h-7\) forces \(\delta_*\le1\) (if \(\delta_*\ge2\), \(h\ge3,\ e\ge2\) and \(2(R-2h+2)>R-3\)). When \(Q=S\) this gives \(d_*\le1\), and (1) then directly improves movement whenever \(H-m-\Delta>1\).

## Free and mixed cuts

Choose \(0\le v\le w-1\), set \(A_0\) to the span of \(v\) actual \(F_i\), and complete it to a general \((w-1)\)-plane \(A\supseteq A_0\). Suppose
\[
 \sum_{i\ \mathrm{unselected}}(W_i\cap A_0^\perp)=A_0^\perp.      \tag{4}
\]
This holds without conditions at \(v=0\), since a form in every \(P_i\) kills every first factor. Then
\[
 d_U\le wH-v(m+\Delta)-M_s .                                   \tag{5}
\]
To see this, put \(W_i^0=W_i\cap A_0^\perp\), of dimension \(w-v\) by label symmetry. Among the remaining labels the span dimension of any \(j\) such spaces is at least \(\min(p-v,w-v+j-1)\) by (4) and submodularity. For any \(s+1\) remaining labels, one can therefore choose generic vectors \(l_i\in W_i^0\) with the other \(s\) independent modulo \(W_i^0\) for each \(i\). Indeed any \(t\) of the other spaces span dimension at least \(t\) modulo \(W_i^0\). The vector Hall criterion follows by induction: if a nonempty proper sublist attains equality, choose there first and use the quotient for the rest; otherwise take any nonzero vector in the first space and quotient by its line. Independence is open, so impose the finitely many conditions together. These \(s+1\) vectors span an \((s+1)\)-plane intersecting each of the selected spaces in its specified line, proving the desired full-spark property on a nonempty open of \((s+1)\)-planes in \(A_0^\perp\). Thus for the general completion \(\ell_i=W_i\cap A^\perp\) are full spark of rank \(s+1\). Apply the surjectivity and contraction argument of (1) to the \(r-v\) unselected labels. The \(v\) actual evaluations cost at most \(v(H-m-\Delta)\), the other \(w-1-v\) at most \(H\) each. The remaining maps cost at most \(H-M_s\). This proves (5). The product tests (2)–(3) also hold with \(R=r-v,\ e=s+1\), using this new cut.

For \(v>0\) a sufficient test for (4) is the uniform auxiliary submersion in non-equality-routing-and-bounded-obstructions/DUAL_SUBMERSION.md, condition (3) there at \(R'=r-v,\ e'=v+1\), including \(R'\ge e'\). Indeed failure of (4) gives \(x\notin A_0\) with \(x\in P_i+A_0\) at every unselected mark. Choose lifts \(G_i=x-a_i\in P_i\) with \(a_i\in A_0\); they are unique since \(P_i\cap A_0=0\). Choose \(x\) generally in that common intersection of sums, an irreducible bundle on a constant-rank open. These nonzero forms have full-spark coefficients in their span of dimension \(1\le e''\le v+1\) by symmetry of the unselected labels. Their span annihilates every radial and the marked \(G_i\) separately kill the corresponding pairs. This contradicts the auxiliary submersion, whose test is monotone down to \(e''\). No assumption that these coefficients are independent of the pairs is needed.

**O.** Equations (1)–(5) constrain every hypothetical \(p<c\) defect, but do not exclude all such defects. Their gains depend on the actual contact geometry; no new dimension coverage is inferred solely from a stricter conditional movement bound.
