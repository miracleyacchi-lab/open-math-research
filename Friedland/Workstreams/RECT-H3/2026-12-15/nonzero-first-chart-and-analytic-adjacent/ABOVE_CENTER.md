# Actual Fourier incidence above a high-normal center

**M.** Let \(a\ge2k+3\), \(k\ge1\), \(b\ge100a^4\), and remain in the strict H3 range. Write
\[
 d=E-L=k(b-1)+\delta,\qquad k\le\delta\le k(a-k-2)-1 ,
 \quad G=a-k-3,\quad \alpha=k(a-1)-\delta .
 \tag{1}
\]
In particular \(G\ge1\), \(\alpha\ge k(k+1)+1\). Put \(e_{\rm tot}=(k+1)c-r\), \(p=\lfloor(\alpha-1)/(k+1)\rfloor\). The actual tangent span is full if \(e_{\rm tot}\) splits into parts in \([k,p]\); it always does if \(p\ge k+1\), and if \(p=k\) exactly when \(k\mid e_{\rm tot}\). More generally the exact local capacity below permits smaller parts with a separate row-budget check. For \(k=1\) this covers **every** \(c\) and every \(b\le d\le L-3\) at the stated wide size, adjoining the previously proved strip below \(b-1\). These are proofs of full actual rank, not simply necessary inequalities on hypothetical defects.

## Actual mixed model with richer \(R\)

Use the \(k+3\) base rows in the many-high-normal-strips manuscript, with first chart coordinates \(0,t^u,\ldots,t^{(k+1)u},1\). Take \(F\) as the span of \(f=\delta+2\) disjoint group indicators on the \(b\) distinguished second-coordinate vectors. Write \(R\in F\), \(Q_1,\ldots,Q_{k+1}\) for the common row parameters. In all \(G\) extra rows use the eigenbasis pairs
\[
   (e_l+\theta(e_0+e_{k+1}),z_\theta),\qquad M_l z_\theta=\theta z_\theta,\quad z_\theta\in\ker\beta .
\]
Thus \(H_l=-(R+Q_{k+1})M_l+c_l\beta\). In one extra row add the actual mixed radial pair \((e_l+e_0+e_{k+1},Y)\), \(Y=(I-M_l)^{-1}g_0,\ \beta(g_0)=1\), fixing \(c_l=-(R+Q_{k+1})(g_0)\). The exact radial count is
\[
 b+(b-f)+G(b-1)+1=ab-E .
\]
As usual the distinguished radial equations determine row \(k+2\), and the others are precisely \(R\in F\) and the stated graph formulas. The genuine mixed normal equation at selected \(i\) is \((R+Q_{k+1})(g_0+M_l y_i)=0\); ordinary rows test their values modulo the Gale right code. The own-column vanishings make the \(\beta\)-adjustments invisible.

## Exact local test

Use a block of \(n=(k+1)u-e<b\) selected labels with \(h=n-u\) Gale rows, \(0\le e<u\), \(n\ge3e\), and suppose
\[
 fe\le n\le fu.
\]
Give each indicator group between \(e\) and \(u\) owned labels, possible by those inequalities. The free \(R\)-space dimension after the owned zeros is \(f u-n=(\delta+1-k)u+e\). Use the normalized Fourier polynomial algebra from the high-normal strip proof. First chart coordinate zero ensures the \(Q\) equations do not involve \(R\), and in the normalized limit \(Q_{k+1,j}(z)=z^{u-e}S_j(z)\). Outside \(S_j\) has \(e\) parameters; owned ones have \((e-k)_+\) by the normalized prefix tests. If \(0<e<k\), the first \(e\) independent tests of the same tail determinant already force owned \(S_j=0\). These facts do not assume distinct \(u\)-th powers at the limiting roots; the analytic normalized charts transfer the rank test to genuine nearby nodes.

Write
\[
 P_j(z)=R_{g(j)}(z)+z^{u-e}S_j(z)\in\mathbb C[z]_{<u}.
\]
The map from normalized candidate variables to the whole list \(P_j\) is injective. Indeed if all \(P_j=0\), each \(R_g\) is divisible by \(z^{u-e}\) and vanishes at its at least \(e\) nonzero owned nodes, so \(R_g=0\), and then all \(S_j=0\). This argument also covers \(e=0\), where \(S=0\) and only the \(R\)-parts remain.

At each selected node the graph coefficients can sample any linear combination of the \(P_j(t_i)\)'s, independently in every extra row: prescribe \(M_l y_i\), or \(g_0+M_l y_i\) in the mixed row, then adjust solely its own coordinate to hit the desired \(\beta\)-condition, a change invisible because \(P_i(t_i)=0\). The selected vectors \(y_i\) are part of a basis; there are no cross-node restrictions on those columns. The simple-spectrum and \(I-M_l\) invertibility requirements are open and coexist with the rank witness; no fixed \(Y\) is needed here because the mixed equation has zero right-hand side automatically.

Let \(Z\) be the common zero set among marked nodes of a nonzero \(P\)-list, \(z=|Z|\le u-1\). For fixed candidate, a mixed row gives \(n-z\) independent linear equations on its multipliers. An ordinary row gives all \(h=n-u\) independent equations after quotienting by the right code: in support away from \(Z\) the evaluation code intersection has dimension \(u-z\). Thus there are \(T-z\) independent graph conditions, \(T=Gh+u\).

Before common zeros the variable dimension is
\[
 N_0=be-n\min(k,e)+(\delta+1-k)u+e .
\]
If \(z<e\), for fixed \(R\), just one outside column loses \(z\) dimensions from its \(e\) parameters by evaluating at the \(z\) distinct roots. Thus the projective candidate space has dimension at most \(N_0-z-1\). If \(z\ge e\), fixed \(R\) uniquely determines every \(S_j\) from its values at those roots. Moreover the \(P\)'s in the same group agree, since their \(S\)-differences vanish on \(Z\). The candidate vector dimension is therefore at most
\[
           \min\{(\delta+1-k)u+e,\ f(u-z)\}.
\]
The second bound uses the injectivity of the \(P\)-list representation and the fact that each group polynomial lies in the \(u-z\) dimensional vanishing space. If \(u-z\ge(G+1)e\), the first bound is at most \(T-z=kGu-Ge+u-z\) by \(\delta+1-k\le kG\). Otherwise the second is \(< f(G+1)e\). If \(e/u\le k a/b\), this is at most \(k^2 u/(100a)<T-z\), using \(f\le ka,\ G+1\le a,\ b\ge100a^4\) and \(h=ku-e\). Thus \(N_0\le T\) suffices in both cases by incidence dimension, with the projective subtraction of one; finitely many zero patterns suffice. For \(e=0\) just the second case applies. Consequently the block injects under the exact numeric test
\[
       E e +(k+1)(k-e)_+n\ \le\ \alpha n,                   \tag{2}
\]
where \(E=(k+1)b+a-k-2+\delta\), \(\alpha=k(a-1)-\delta\); this is precisely \(N_0\le T\). Inequality (2) implies the bound on \(e/u\) used above, since \(Ee\le\alpha n\) rearranges to \(L e\le\alpha u\) and \(\alpha\le ka\). All graph tests transfer from normalized roots to genuine nearby charts and then actual generic pairs, as in the earlier proof.

## Global arithmetic and the remaining residue condition

For a block part \(e_i\ge k\), (2) reduces to \(n_i\ge E e_i/\alpha\). For a part \(0\le e_i<k\), set \(\alpha_i=\alpha-(k+1)(k-e_i)\) (this is positive since \(\alpha\ge k(k+1)+1\)); its precise third-dimension lower bound is
\[
 u_i\ \ge\ \left\lceil\frac{(L-k+e_i)e_i}{\alpha_i}\right\rceil
\]
since \(n_i=(k+1)u_i-e_i\). Any partition into parts with total \(e_{\rm tot}\) obeying these local budgets and \(n_i<b,\ fe_i\le n_i\le fu_i\), and with \(\sum u_i\le c\), may be filled to total \(c\) using \(e=0\) blocks if necessary. This gives exactly \(r\) labels. For \(e=0\) the condition \(n\le fu\) holds since \(f\ge k+2\), and \(u=1\) blocks are allowed.

For the stated full-rank result, use only parts \(k\le e_i\le p\). The critical inequalities give \(e_{\rm tot}<\alpha(a-k-1)/(k+1)\) and \(e_{\rm tot}+1>(r-1)(\alpha-1)/(E+1)\). If \(p\ge k+1\), then \(\alpha-1\ge(k+1)^2\) and \(e_{\rm tot}\ge k(k+1)\): use \((r-1)/(E+1)\ge(k+1)/(k+2)\) at the stated size. Thus \(k\lceil e_{\rm tot}/p\rceil\le e_{\rm tot}\) (the worst threshold \(kp/(p-k)\) is \(k(k+1)\)). This gives at most \(2a\) parts, since \(p\ge\alpha/[2(k+1)]\). If \(p=k\), the explicit divisibility criterion supplies the parts, again at most \(2a\).

For each chosen part, give it \(n_i\) of parity class \(n_i+e_i\equiv0\bmod(k+1)\), with lower endpoint \(E e_i/\alpha\) and upper endpoint \(b-1\). Round the endpoints to the residue. All intervals are nonempty because the leading slope of the lower endpoint is at most \(1-1/\alpha\), with \(b/\alpha\ge100a^2\). The local conditions \(fe_i\le n_i\le fu_i\) hold automatically: \(e_i/u_i\le ka/b\) and \(f\le ka\), while \(n_i/u_i\le k+1<f\). The sum of minimum label sizes is at most \(r-b/\alpha+2a(a+1)<r\) by the exact half/fraction gap in \((k+1)e_{\rm tot}<\alpha(a-k-1)\); append zero-part blocks if the maxima do not reach the total. With at most \(2a\) appended zero parts the maxima more than suffice, and the congruences agree. Allocate sizes in steps of \(k+1\) to get \(\sum n_i=r\), whence \(\sum u_i=c\). Simultaneous actual Gale-block injection yields full tangent rank and the established integer-grid bridge.

For \(k=1,\ p=1\) causes no divisibility obstruction. Combining with the strip below \(b-1\) deals with every normal dimension from \(b-a+4\) up to \(L-3\) at \(b\ge100a^4\). For \(k\ge2\), the few residues giving \(p=k\) without divisibility may still pass the smaller-part test (2); no assertion of all such residues or unrestricted H3 is made.
