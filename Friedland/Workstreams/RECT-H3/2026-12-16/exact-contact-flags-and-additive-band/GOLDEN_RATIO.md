# All widths above the golden-ratio third-axis line

**M.** Fix any \(\varepsilon>0\), let \(\varphi=(1+\sqrt5)/2\). All strict H3 formats with \(a\) sufficiently large depending only on \(\varepsilon\) and
\[
                         c/L\ \ge\ \varphi+\varepsilon
\]
have full genuine critical tangent rank and hence the official integer-grid witness. There is **no** upper bound on either \(b\) or \(Q\) other than that implicit in these hypotheses. This is not a proof for \(1<c/L<\varphi+\varepsilon\), or for every bounded \(a\).

In this packet use the matched-graph theorem through \(Q\le a/1000\), and the uniform full-spark outer-code theorem. At d6821a71cef472c5a9c4ca1e2e92311cf0ad2d69 under Friedland/Workstreams/RECT-H3 use 2026-12-16/affine-fiber-and-split-global-ranks/{GRAPH_QUOTIENTS,CONTACT_FLAG}.md, and the following 2026-12-15 manuscripts: quadratic-aspect-and-primitive-negative-path/QUADRATIC_ASPECT.md, full-support-plane-compression-and-actual-periods/LINEAR_Q.md, first-layer-half-square-and-cut-lattices/MOVING_RADIAL.md.

Suppose a counterexample sequence with \(a\to\infty\). The matched-graph theorem allows \(Q>a/1000\), and \(b/a\to\infty\) by QUADRATIC_ASPECT on any bounded-aspect subsequence. Set \(C=c/L\). Then \(Q\le ab/[(C+1)L]\le a/(C+1)\), so \(C\) is bounded, \(E/(ab)\) and \(r/(ab)\) are bounded below by positive constants, and \(q=\lfloor E/B\rfloor\sim Q\), \(B=b-1\). Write \(A=a-1\) and use the same actual spaces \(V,S,Z,U_i,B_i\) and dimensions \(m,H,p_Z=E-H,w,j\) as in the matched graph proof. These apply to both supports including \(p=c\) because \(s=c-w>1\). The radial inequality gives
\[
 H\le \frac{c Qm}{c-w}
       \le\frac{C}{C^2-1}a m\le(1-\eta)a m
\]
for some fixed \(\eta>0\), since \(C\ge\varphi+\varepsilon\).

## 1. Bounded \(m/a\): use all scalar relations at once

If \(m/a\) stays bounded along a subsequence, put \(\rho=20m\). For large \(a\), \(H+\rho\le a(m+j)\). Select \(a\) labels and evenly distribute \(H+\rho\) tangent vectors among their actual \(B_i\). Each local count is \(O(a)<b-a\). As in LINEAR_Q these vectors lift to pair tangent representatives independent modulo the **selected** radials. Choose a basis of their projected span in \(S\), then \(\rho\) further vectors from the list. Write \(X_l\) for the retained lifts, \(i(l)\) their labels. Their number \(D\) is at most \(H+\rho\), and the space \(\Delta\) of scalar dependencies in \(V\) has dimension \(\rho\). With \(\lambda_l\) the coordinate functionals on \(\Delta\), there are unique \(\alpha_i\in\Delta^*\) such that
\[
          \sum_l\lambda_l(d) X_l=\sum_{i=1}^r\alpha_i(d) R_i,
                       \qquad d\in\Delta .
\]
The outside \(\alpha_i\)'s span \(\Delta^*\) by independence modulo selected radials. They are full spark at the generic point: the plane choices and basis selection can be made in an irreducible family preserving every permutation of outside labels. For example take general ordered lists in the selected planes on their relative frame bundles; retain the lexicographically first basis of the projected list on a constant-rank open, and the first remaining vectors. Every test used here depends symmetrically on the outside labels. Some \(\rho\)-tuple is independent, hence all such tuples are simultaneously independent on a dense open.

Now take an arbitrary linear map \(F:\Delta^*\to Z\). If \(F(\lambda_l)\in Z_{i(l)}=Z\cap K_{i(l)}\) for every retained lift, then \(F(\alpha_i)\in Z_i\) for every outside \(i\), by applying MOVING_RADIAL to the tensor relation induced by \(F\). In the space of maps \(F\), the hypothesis costs at most \(D w\) conditions. Consequently the outside conditions cost at most \(D w\) **in total**. As \(Z^*=V/S\), these conditions include annihilation against all projected pure second arms, giving
\[
 \dim\sum_{i\ {\rm outside}}\alpha_i\otimes (U_i+S)/S\ \le\ Dw ,
 \qquad
 \dim\sum_{i\ {\rm outside}}\alpha_i\otimes U_i
           \le (H+\rho)w+\rho H .
\]
On dividing by \(\rho E\), the right side is at most \(.131+o(1)\): use \(w\le L\), \(H\le Qm\,C/(C-w/L)\), and in detail
\[
 \frac{Hw}{20m E}
 \le \frac1{20}\frac{C}{C-1}
 \le\frac{1}{20}\frac{\varphi}{\varphi-1}<.131 .
\]
Use also \(w/E\le1/Q\to0\) and \(H/E=O(m/b)=o(1)\). This contradicts the full-spark outer-code lower bound \(1/6-o(1)\).

## 2. Unbounded \(m/a\): use the contact flag before the graph tests

It remains to assume \(m/a\to\infty\). Write \(n=\dim\pi_1 J_i\le A\), \(D_0=c-L\). The actual contact inequality of CONTACT_FLAG gives
\[
         (D_0+j+n)H\le Q D_0 m+w m+(E-w)n.
\]
Indeed insert \(g=E-H-w,\ t=m-n\), and \(r=cQ+\sigma/L\), dropping the nonpositive remainder \(-\nu-\sigma(1-m/L)\). Here \(D_0\gg L,\ Q\to\infty,\ n/m\to0\), so \(H\le(1+o(1))Qm\). Subtracting from \((D_0+j+n)E\) gives
\[
 (D_0+j+n)p_Z\ge Q(D_0w+cj)-wm+wn
                \ge Qw(D_0+j-m/Q),
\]
and hence \(p_Z\ge(1-o(1))Qw\).

Use the matched-graph specialization with the following layout adjustment. Write \(E=qB+\ell,\ 0\le\ell<B\). Take \(n_*=\lfloor q/4\rfloor\) paired \(2B\)-blocks with five tests each, \(q-2n_*-2\) single \(B\)-blocks with the one base-axis test each, and a last block of dimension \(2B+\ell\) with sixteen tests. The row cost is at most \(q+3n_*+51\le a\) eventually because \(q/a\le1/(\varphi+1)+o(1)\). The same actual eigenbasis construction gives all these tests simultaneously, with the same closed-incidence argument.

For \(M=\dim(S\cap U_i)\ge m-A=(1-o(1))m\) as a lower bound, set \(z=B-M\le w\). On each paired block the intersection of a candidate \(H\)-plane has dimension at least \(2M+\min(M,z)/5\), on a single block at least \(M\), and for \(M>B/2\) the last block has intersection codimension at most \(2z\). These are the exact local Schubert estimates of the matched-graph proof. For \(M\le B/2\), summing dimensions gives
\[
 H\ge(q-2+n_*/5)M\ge(1.05-o(1))Qm,
\]
a contradiction. For \(M>B/2\), summing codimensions gives
\[
 p_Z\le(q-n_*/5)z\le(.95+o(1))Qw,
\]
also a contradiction. This completes the theorem. The ordinary bounded-grid conclusion follows from the nonzero literal maximal minor by coordinatewise interpolation. There is no numerical experiment or official acceptance claim in this proof.
