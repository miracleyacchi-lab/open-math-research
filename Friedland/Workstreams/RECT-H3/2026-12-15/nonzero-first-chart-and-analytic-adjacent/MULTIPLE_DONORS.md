# Independent whole-donor first jets: exact multi-donor rank and allocation barrier

Work in the setup of the companion whole-donor first-jet proof: middle-axis coordinate groups, \(n=a-2,\ c\le r\), common generic pairs \(x_l,z_l\), \(U_l\), \(K_I\) as defined there. These are actual tangent differential computations, not abstract row budgets. Let \(|I|=n\) be one receiver and let \(J_1,\ldots,J_m\) be distinct donor groups of size \(n+1\), all pairwise disjoint from one another and from \(I\). In \(J_j\) choose a single pivot \(i_j\), and perturb its middle factor toward the receiver; retain all old dependencies separately within each donor. Assume \(m\ge1,\ a\ge m+3,\ c>(m+1)n+m\). Then the receiver annihilator after these first jets has exact dimension
\[
                 \big[(m+2)c-(m+1)r-(m+1)n-m\big]_+ .             \tag{1}
\]
No independence of donor projection operators is assumed. This is a local theorem; one should not sum receiver gains if routing from a shared donor without a joint rank proof.

**Geometry and exact normal reduction.** At the intended generic point the receiver and donor-minus-pivot dual supports are all 2-planes, with the receiver support disjoint from each donor support. A receiver conormal \(F\in K_I\) survives iff for each \(j\) there exists \(G_j\in K_{J_j\setminus i_j}\) with \(G_j-F\in U_{i_j}^\perp\). Each \(G_j\) is unique as \(K_{J_j}=0\). This is exactly the single-donor geometric extension, proven in the companion for the entire true kernel. The supports imply \(G_j(z_{i_j})=F(z_{i_j})=0\), and \(x_{i_j}^tG_j=x_{i_j}^tF\) as covectors on \(C\). Thus \(x_{i_j}^tF\) vanishes at all donor-minus-pivot \(z_l\). Together with the radial test \(x_l^tF(z_l)=0\), this forces \(F(z_l)=0\) for these labels: the restrictions of \(x_{i_j}\) and \(x_l\) to the receiver support are independent generically. Those are two literal covector evaluations on a 2-space. The same tests are simultaneously possible by the special supports below.

Consequently \(F\) vanishes on all \(Z=(m+1)n+m\) owned and pivot vectors. For each \(j\) so does \(G_j\): at its own labels and own pivot this was already imposed; at a remaining selected label \(l\), the two evaluations \(x_l^tG_j(z_l)=0\) and \(x_{i_j}^tG_j(z_l)=x_{i_j}^tF(z_l)=0\) are generically independent on its support. The \(Z\) factors are independent; pass to a quotient of dimension \(c'=c-Z\), with \(R'=r-Z\) external labels and evaluation code \(\mathcal C\subset\mathbb C^{R'}\) of dimension \(c'\). Put \(h=R'-c'=r-c\).

Choose bases on all supports making the second basis element on each donor vanish at its own pivot. On the receiver write \(F=(u,v)\); its external radial equations say \(v=D_0u\) coordinatewise for a diagonal slope matrix \(D_0\). For all \(j\), \(G_j=(\alpha_j u+\beta_j v,v_j)\) with external radial equations \(v_j=D_j(\alpha_j u+\beta_j v)\); \(\alpha_j,\beta_j\) are the receiver coordinates of the pivot \(x_{i_j}\). The receiver and all donor normal equations have now been accounted for: the only conditions on \(u\in\mathcal C\) are
\[
       D_0u\in\mathcal C,\qquad D_j(\alpha_j I+\beta_j D_0)u\in\mathcal C\quad(1\le j\le m).
\]
The annihilator dimension is at least \([c'-(m+1)h]_+\) by taking all \(m+1\) maps to the quotient by \(\mathcal C\).

**Exact saturation.** Select \(m+3\) independent coordinate covectors \(f_0,f_1,g_0,g_1,\ldots,g_m\) on the first axis. Take \(X_I=\operatorname{ann}(f_0,f_1)\) and \(X_{J_j\setminus i_j}=\operatorname{ann}(g_0,g_j)\), with own bases chosen generically there. Take pivot \(x_{i_j}\) with \(f_0=g_0=1,\ f_1=g_j=0\) and \(g_l\ne0\) for \(l\ne j\). Then \(\alpha_j=1,\beta_j=0\). The generic radial independence of every claimed pair of evaluations on supports at fixed \(Z\)-labels holds: at all opposite groups the relevant second covector \(f_1\) or \(g_j\) is not identically zero on that group's first-factor plane, or was prescribed nonzero on a pivot. It follows by nonempty open conditions on each basis of each owner group. At the external labels prescribe the \(m+1\) slopes via the independent covectors: set \(g_0=1\) and \(g_j=-1/s_j\) to realize arbitrary nonzero donor slopes \(s_j\). The \(f_0,f_1\) values are free independently. Thus all slopes vary independently, despite a common donor denominator. Radial independence of all \(r\) products is separately open and achievable: the \(Z\) selected \(z_l\)'s are independent, and external unconstrained products add one dimension at a time in the constrained family before imposing the desired slopes. Therefore the rank-witness open on this irreducible affine specialization family intersects the radial independence open.

Use a Vandermonde \(\mathcal C\) at distinct nonzero nodes \(t_l\) and slope values \(t_l^h,t_l^{2h},\ldots,t_l^{(m+1)h}\). Recursively the \(q\)-th test forces the representing polynomial to have degree \(<c'-qh\): after passing the first \(q-1\) tests, its product with \(t^{qh}\) still has degree \(<R'\), so code membership is literal rather than modulo the node product. Zero is forced once \(c'-qh\le0\). If \(h=0\), all tests are automatic and (1) is again exact. This attains the lower bound on the residual. The specialization of pivots only imposes the stated actual relations; because maximal rank is open in the pair data and the initial donor and receiver ranks can be chosen maximal on the same specialized family, the resulting inequality also holds for generic pairs. Alternatively use the displayed normal system with unique extension variables, whose coefficient matrix has algebraic entries on the open of fixed support dimensions. This proves (1).

**Barrier for disjoint allocations (a precise limitation).** Consider strict H3 with \(a\ge5\), using only groups of sizes \(a-1\) and \(a-2\), and only donors dedicated to one receiver. There are \(E-b\) receivers and \(2b-E\) donors. If every receiver uses at least one such donor and the exact local bound (1) is the only way its residual is killed, let \(m\ge1\) be the minimum number assigned to a receiver; varying counts cannot beat the minimum required by (1). Necessarily
\[
      E\le \frac{m+2}{m+1}b,\qquad (m+2)c\le(m+1)r+(m+1)n+m.
\]
These are incompatible indeed for any admissible \(c\), not just the maximal one at its \(E\). The lower endpoint of the critical ceiling gives \(c>(r-1)(b+n)/(E+1)\), hence
\[
    (m+2)c> (m+1)(r-1)(b+n)/(b+1).
\]
Combining gives \((r-1)(n-1)/(b+1)<n+2=a\). But \(r\ge(a-3/2)b,\ b\ge a,\ a\ge5\) imply
\[
   (r-1)(a-3)/(b+1)\ \ge\
   \big((a-3/2)a-1\big)(a-3)/(a+1)\ > a.
\]
The last strict inequality holds at \(a=5\), and after expanding at \(a=5+x\) its numerator minus \(a(a+1)\) is \(x^3+(19/2)x^2+(45/2)x+3\), all positive for \(x\ge0\). Thus first-layer closure needs shared-donor coupling, unequal group sizes, or an unrelated construction; reusing private donors as if independent does not work. No claim about all architectures, all H3, or Lean.
