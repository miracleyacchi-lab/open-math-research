# Pure second-axis expansion at unbounded aspect ratio

All statements are paper-level, characteristic zero. Use strict rectangular H3 and
\[
 N=ab,\quad L=a+b-2,\quad r=\lceil abc/(L+c)\rceil,\quad E=N-r,
 \qquad X=(b-1)/(a-1),\quad Q=E/L.
\]
Here \(Q\) is a scalar, not the left support. At the input commit c703cfc34e3274b24fd9f8cbdc486789e953cd23 the dependencies below are under Friedland/Workstreams/RECT-H3/2026-12-15.

**Theorem.** The full tangent sum is surjective for every strict format with
\[
 a\ge10^4,\qquad X\ge6/5,\qquad c\ge48 X L,\qquad E\ge2 X L .
\]
There is no upper bound by a constant on \(X\), nor any hypothesis on the Gale rank or containment. Moreover even dropping \(E\ge2XL\), any defect in the remaining stated range must have \(p<c\), since \(p=c\) forces \(E>c\). Outside these gates the argument does not prove the general claim.

## Common inputs for both support branches

Suppose a generic defect. Use the simultaneous notation of uniform-high-rank-contact/{LIFTS,PROOF}.md and non-equality-routing-and-bounded-obstructions/CONTACT_REFINEMENTS.md. In particular \(p\) is the right span dimension, \(s=\dim(P\cap K_i)\), \(w=p-s\), \(j\) the restricted Hessian rank, \(m=L-w-j=\dim J_i\), \(\nu>0\) the right nullity and \(\sigma=rL-cE\). Write
\[
 S=\sum J_i\subset(W/P)^*,\quad U=\dim S,\quad n=r+U,\quad
 \delta=\rho-s=m-L+2k+\lambda,\quad
 u=a-1-k,\qquad \Delta=u(b-1-k).
\]
We use \(\delta\) only for the horizontal rank here, not for the support gap. A true nonzero dependence has a nonzero pair velocity (independence of the radials) and all these velocities belong to the \(J_i\). In particular \(m,U\ge1\), \(E>p\).

The following three estimates hold together:
\[
 U\le \frac{rm}{c-L},\qquad
 \Delta\le\frac{rm}{c-L},\qquad
 g_{\delta+1}(n)-n\le L U. \tag{1}
\]
Indeed for \(p<c\), \(U=E-p\) by the contact lift. The movement bound gives
\((c-w)(U-m)+\nu+\sigma+w\Delta\le (r-c)m\) and \(U-m\ge j+\Delta\), proving the first two. The vertical shadow bound with this \(n=N-p\) gives the third because its right side after subtracting \(sn\) is \(wU-(\nu+rw-cp)-rj\), with \(\nu+rw-cp=\dim\mathcal U_B\ge0\).
For \(p=c\) the movement bound gives \(c\Delta\le(r-c)m-\nu-\sigma\). Apply the vertical shadow proof using the actual \(n=r+U\): the radial span contains the radials and all their \(J_i\) derivatives modulo them. Thus
\[
 0\le g_{\delta+1}(n)-n \le rm-\nu-\sigma-sU.
\]
Since \(s=c-w\ge c-L\), this gives the first bound. The contact identity yields \(rm-\nu-\sigma=\dim\sum F_i\otimes J_i\le cU\), proving the third. In either case \(n\le N\).

## Direct pure directions

Let \(\mu=\dim(J_i\cap(0\oplus B/\langle y_i\rangle))\) in the local pair tangent. Then
\[
 \mu\ge m-\delta-u,\qquad
 U\ge T\mu,\qquad T=\lfloor E/(b-1)\rfloor. \tag{2}
\]
Indeed \(B_i\cap\ker H_{F_i}\subset J_i\) has dimension \(L-2k-\lambda=m-\delta\). Its projection to first velocities has dimension at most \(a-1-k=u\), since the left kernel of \(F_i\) contains \(x_i\). For the second assertion, \(T\le a\) because \(r\ge a\). The spaces \(x_i\otimes B\) at any \(T\) selected labels are in direct sum. Modulo them the \(r-T\) old radials project to generic independent products in \((a-T)\times b\), since \(r-T\le(a-T)b\). Thus the selected pure second tangent spaces remain in direct sum in the radial quotient after dividing each by its own radial. This uses no general-position hypothesis on the subspaces \(J_i\).

Under the theorem's hypotheses, \(Q\ge 2X\), \(Q\le N/c\le a/(48X)\), hence \(X\le\sqrt{a/96}\). Use \(r-cQ=\sigma/L<1+c/L\). In particular
\[
 \frac r{c-L}
 < Q\frac{1+1/(cQ)+1/(LQ)}{1-L/c}
 \le Q(1+.032/X).
\]
For the last step use \(L\ge 19998,\ Q\ge2X,\ c\ge48XL\). By (1)
\[
 u\le \frac{Q(1+.032/X)m}{b-a}<.060\,m/X.
\]
Indeed \(Q\le ab/(48XL)\), \(b-a=(X-1)(a-1)\), \(b\le Xa\), so the coefficient after multiplying by \(X\) is at most
\((1+.032/X)(a/(a-1))^2 X/[48(1+X)(X-1)]<.060\)
at \(X\ge1.2\). Finally \(T=\lfloor Q(1+1/X)\rfloor\ge Q(1+.5/X)\). Therefore (1) and (2) give
\[
 \frac{\delta}{m}\ \ge\ 1-\frac{U}{Tm}-\frac um
 >\frac1X\left(\frac{.5-.032}{1+.5/X}-.060\right)
 >.27/X . \tag{3}
\]

If \(m\ge a/8\), then \(\delta>.27 a/(8X)>.33\sqrt a\). Consequently
\[
 \binom{\delta+11}{11}\ge\delta^{11}/11!>
 (.33\sqrt a)^{11}/11!> a^{5/2}/\sqrt{96}\ge N.
\]
The penultimate comparison already holds at \(a=10^4\) and improves thereafter. By normalized shadow growth in all-equality-and-negative-transfer/CONTACT_SHADOW.md at degree 11, \(\delta n/12\le g_{\delta+1}(n)-n\). By (1) and \(n\ge r\) this implies \(\delta/m\le 12 L/(c-L)\le 12/(48X-1)<.27/X\), contradicting (3). Thus \(m<a/8\).

## Plane incidence and conclusion

For clarity here is the plane version of non-equality-routing-and-bounded-obstructions/DUAL_SUBMERSION.md used in this proof. For \(t+m\le a\), put \(e=tm-U>0,\ R=r-t\). If \(R\ge e\) and \(2K(R-e+1)>eN+(e-1)R\), where \(K=\min\{k':1\le k'\le a,\ k'(a+b-k')>R\}\), then
\[
                   tm(L-m)\ge e(E-U). \tag{4}
\]
At each selected label take the entire \(m\)-plane of actual pair velocities \(J_i\), in projective pair charts. All their lifts together are independent modulo the selected radials. Indeed the first-velocity projection at \(i\) has dimension at most \(m\) in \(A/x_i\). Modulo that projection, the other first marks span a space of dimension at least \(a-1-m\); some \(t-1\) are independent there, so every such subset is by generic permutation symmetry fixing \(i\). Thus the first-velocity projection meets the span of the other selected first marks trivially modulo \(x_i\). The second axis is identical. Projecting a relation modulo all selected first marks and using independence of the selected second marks forces every first velocity to vanish; transpose for second velocities.

The projected planes together have rank at most \(U\). Take a general \(e\)-plane of relations (no equality of rank is assumed), lifting them uniquely to radial sums. The coefficient columns of the old labels have rank \(e\) by the preceding independence and every \(e\) old columns are independent by permutation symmetry. Here the extra Grassmann choice is made on the open of constant relation rank, so the family remains irreducible and symmetric in the old labels. The auxiliary submersion of DUAL_SUBMERSION.md applies to the old marks and their coefficients, giving \(eN\) independent equations. Beyond the generic pairs the parameters cost \(tm(L-m)\) for the selected planes, \(e(tm-e)=eU\) for the relation plane and \(er\) for coefficients, in fixed Grassmann charts. Dominance proves (4).

Take \(t=\lceil(U+a/2)/m\rceil\). Then \(a/2\le e<a/2+m<.625a\), and \(t\le Q(1+.032/X)+a/2+1<.53a\), so \(t+m<a\). Since \(r\ge60N/61\), \(R>.98N,\ R-e+1>.97N,\ K>.85a\) (use \((a-k')(b-k')\ge .0225N\) for \(k'\le.85a\)). Thus the required submersion test holds: its left side exceeds \(1.649aN\) and its right side is below \(1.25aN\).
But \(U\le Q(1+.032/X)m<.13aQ,\ U/L<.065Q\), so
\[
 e\left(Q-1-\frac UL\right) > (a/2)(.935Q-1)>.13aQ>U
\]
because \(Q\ge2.4\). Hence \(e(E-U)>(U+e)L=tmL\), contradicting (4).

The conclusion is a general proof on the stated domain, not a finite extrapolation. The usual grid conclusion follows by the nonvanishing of an \(abc\)-row tangent minor: each entry has degree at most two and the determinant has degree at most \(2abc\), so univariate interpolation in each coordinate gives a witness in \(\{0,\ldots,2abc\}\). No Lean or upstream acceptance is asserted.
