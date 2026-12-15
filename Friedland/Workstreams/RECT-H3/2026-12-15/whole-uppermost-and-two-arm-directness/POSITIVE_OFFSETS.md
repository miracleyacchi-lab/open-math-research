# Positive signed offset Fourier strips with actual equal commuting rows

**M.** Let \(s=k+1\), \(a\ge2k+3\), \(k\ge1\), \(A=a-2,\ L=b+A\), and suppose \(d=kb+j\), \(j\ge0\). Put \(G=a-k-3,\ p=s+j,\ E=sb+C,\ C=A+j,\ \alpha=kA-j\). An actual rectangular H3 Gale block on \(n=su-e\le b\) labels of right code dimension \(u\) is injective if
\[
 k\le e<u,\quad pe\le n,\quad \alpha u\ge Le.
\]
For \(e=0\), \(u=1,n=s\) is also possible if \(p\le b,\ \alpha\ge0\) (arbitrary \(u\) works when \(b-n\) has room for any unowned groups). Consequently, all \(c\) in these actual H3 layers are covered for
\[
 b\ge10a^5,\qquad 0\le j\le k(a-2)-(k+1)(2k-1)-1.
\]
This includes the \(d=kb\) strip and grows to offsets of order \(a^2\) when \(k/a\) is in a fixed interior subinterval of \((0,1/2)\). No full H3 claim.

## Actual block proof

Use the distinguished \(b\) basis pair marks from `Friedland/Workstreams/RECT-H3/2026-12-15/exact-fourier-incidence-and-quadratic-rounding/MODEL.md`, commit f96d030f108cd0b7af29f4328f4be52afa4f2b0a (the higher-order own-cuts proof). Require the first row \(R\) lie in the span of \(p\) coordinate group indicators, by \(b-p\) genuine row-0 annihilator pairs. Each graph row \(l\) uses \(b-1\) genuine pairs \((e_l+\theta e_0+\theta e_{k+1},z)\) with \(z\) an eigenbasis vector of the chosen simple-spectrum \(M_l:B\to\ker\beta\) on \(\ker\beta\), and eigenvalue \(\theta\). Thus \(H_l=-(R+Q_{k+1})M_l+c_l\beta\). The remaining row at index \(k+2\) follows from the distinguished radials. This gives precisely \(b+(b-p)+G(b-1)=ab-E=r\) independent pairs. The free common radial annihilator coordinates are \(R,Q_1,\ldots,Q_{k+1},c_1,\ldots,c_G\).

Distribute \(n\) selected distinguished labels over all the groups, each between \(e\) and \(u\) if \(e>0\). This is possible since \(pe\le n\le pu\). Each R group is a polynomial of degree \(<u\) vanishing on its own labels, so R has dimension \(pu-n\). By the actual distinguished-pair Fourier core and normalized own-column constraints in MODEL, each \(Q_{k+1}\) column is the injective top \(u\)-block of \(p_nS\), \(\deg S<e\), while \(k\) independent own constraints at each selected column leave \(be-kn\) dimensions. These claims use no mixed graph rows, only the distinguished marks. If \(e=0\), \(Q=0\). Any nonzero residual tuple has \(P=R+Q_{k+1}\ne0\): for \(e>0\), if \(Q_{k+1}=-R\), each indicator polynomial lies in the common \(e\)-dimensional top-block image and vanishes at at least \(e\) of its own selected nodes. Evaluation on those nodes is an isomorphism generically, by the \(p_n=z^n-1\) limit where that image is \(z^{u-e}\cdot\mathbb C[z]_{<e}\) (with distinct nonzero limiting nodes). Thus \(R=Q_{k+1}=0\), which kills all \(S\). The interpolation-rank opens and normalized own-cut opens coexist.

At every selected node with \(P(t_i)\ne0\), its own \(i\)-th coordinate is zero, hence it is not proportional to \(\beta\) and the scalar \(P(t_i)M_l y_i\) is freely variable. These scalar choices are independent across \(i\), because the selected \(y_i\) form a subset of a basis. There are at most \(u-1\) common zero nodes, so modulo the evaluation code for \(c_l\), arbitrary values at the nonzero nodes have exact rank \(n-u\). The graph maps \(M_l\) vary independently; their simple-spectrum condition is a nonempty open. The codimension at a fixed nonzero candidate, minus its affine parameter dimension, is
\[
 G(n-u)-(be-kn+pu-n)=\alpha u-Le .
\]
Projectivize and use incidence to obtain generic genuine zero kernel. If \(e=0,u=1,n=s\), choose \(s\) groups owning one distinguished label each, populate the remaining groups with unowned labels, use exactly the same incidence with \(Q=0\). This also covers \(G=0\) when the budget forces the candidate space to have dimension zero.

## Critical assembly

Here \(r=Xb-C\), \(X=a-k-1\), \(\sigma=\alpha c-LT\) with \(T=sc-r\). If \(T\le0\), fill with \(e=0\) blocks and add independent Gale unit rows for unused labels. For \(T>0\), the critical upper inequality \(c\le rL/E\) gives \(T<\alpha X/s\), and the lower strict bound \(c>(r-1)L/(E+1)\) gives
\[
 T+1>(r-1)(\alpha-1)/(E+1)>k.
\]
At stated width \(r-1\ge(X-1)b\), \(E+1\le(s+1)b\), \(X-1\ge s\), and \(\alpha-1\ge s(2k-1)\), proving the last inequality. Let \(P=\lceil\alpha/s\rceil-1\ge2k-1\) and \(P\ge\alpha/(2s)\). Split \(T\) into \(J=\lceil T/P\rceil\le2a\) parts \(k\le e_i\le P\); since \((J-1)P\ge Jk-1\) for \(J\ge2\), the lower total is feasible. With \(u_i=\lceil Le_i/\alpha\rceil\), \(n_i=su_i-e_i\), one has \(u_i>e_i\) and \(n_i\ge Ee_i/\alpha\ge pe_i\) since \(p\le a^2,\,\alpha<a^2,\,E\ge 2b\). Also
\[
 n_i<Ee_i/\alpha+s\le b-b/\alpha+C/s+s <b.
\]
The exact quotient division is
\[
 rL/E=Xb/s+(sXA-aC)/s^2-aC\alpha/(s^2 E).
\]
The last positive correction is below \(1/s^2\) at stated width, so every integral \(c\le rL/E\) lies below the base \(1/s^2\)-lattice point by at least \(1/s^2\). Hence \(\sigma\ge(E-aC\alpha)/s^2>2a\alpha\): in fact \(C,\alpha<a^2\), \(s<a\), and \(E\ge20a^5\) suffice. This covers \(\le J(\alpha-1)\) ceiling loss. Fill with \(e=0,u=1\) blocks for remaining c, and take generic intersections of all finitely many genuine block rank opens. Full ordinary tangent rank yields an integer-grid witness via its maximal minor of degree \(\le2abc\).

The difference from a conditional dimension budget is the explicit use of the diagonal actual eigenpairs \((e_l+\theta e_0+\theta e_{k+1},z)\) for each graph row and the proof that no cancellation of their shared functional survives the owned cuts. The older \(d=kb\) proof with separate \(R,Q\) commuting maps is compatible but not needed for these local hypotheses.
