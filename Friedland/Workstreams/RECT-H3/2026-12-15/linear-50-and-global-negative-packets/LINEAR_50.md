# Removing the separate aspect condition at coefficient 50

**Theorem.** For all strict rectangular H3 parameters with
\[
               a\ge1000,\qquad ac\ge50 b^2
\]
the ordinary tangent sum is surjective and the original integer-grid conclusion holds. This combines the mixed Hessian rectangles and long radial selections arguments (and their listed inputs). It does not assume \(a\ge1000(b/a)^2\). We give the changes to the two proofs explicitly.

Use \(X=b/a,\ Q=E/L,\ Y=Q-1\) and the same \(m,H,n_1,n_2,\delta\) as there. Now \(a>50X,\ L/c\le .04/X,\ r\ge25N/26\). We may assume \(E>L\). In both branches
\[
        H\le (1+.043/X)Qm,\qquad
        n_1>.40m/X,\quad n_2>.45m .                          \tag{1}
\]
Indeed \(\sigma/(cE)<1.04/L\le .00104/X\), while \((1+.043/X)(1-.04/X)\ge1+.00128/X\). Use \(H\le rm/(c-L)\). Fractional pure-arm interpolation in both orientations applies as in the mixed-rectangle proof, with relative factor \((1+.043/X)/(1-2/a)\le1+.089/X\). More precisely
\[
 \frac{X n_1}{m}\ge \frac{.999 X}{1+X}-.089,\qquad
 \frac{n_2}{m}\ge1-\frac{1+.089/X}{2}.
\]
Here \(A/L\ge .999/(1+X)\) and \(A/L\le1/2\).

## \(E\ge2L\)

The test (M) of the mixed-rectangle proof holds under the weaker gates
\[
                 x\le n_1,\qquad y\le n_2,\qquad x+y\le m .
\]
To check the generic rank \(xy\) in Step 2, first specialize \(V_1\) to contain as much of \(\ker\pi_2\subset J_i\) as possible and be injective under \(\pi_1\). This works since the first projection is injective on that kernel and has rank at least \(x\), so an independent set there extends. The second projection of \(V_1\) has dimension \(\max(0,x-m+n_2)\). Choose \(V_2\) with \(y\) independent second projections modulo this space, possible by the new gates. The quotient in Step 2 now gives \(xy\) independent products. This is an open rank condition, hence holds for general \(V_1,V_2\); no restriction of the Grassmann fibers is imposed in the cost calculation.

Here \(Q\le a/(50X)\). The calculation of (5) in that proof gives
\(d-H+m+j\ge.92Y(L-m)\) since \(2L/c\le .08\). The same submersion tests hold through \(.75a\): all required old counts exceed \(.9605N\) because \(r\ge25N/26\) and \(a\ge1000\). After subtraction of \(.75a\) they exceed \(.959N\); minimum rank is \(>.8a\), and \(2(.8)(.959)>1.5\).

For \(m\ge.17a\) choose
\[
      x=\lceil .3m/X\rceil,\qquad y=\lceil3.6QX\rceil,\qquad
      e=\lfloor\min(m,.75a)\rfloor .
\]
Since \(m\ge170,\ m>8.5X\), we have \(x<.418m/X\); to see \(x\le n_1\) use \(x\le.306m\) for \(X\le1.2\), and \(Xn_1/m\ge .999(1.2)/(2.2)-.089>.45\) for \(X>1.2\). Also \(y\le.072a+1<.43m\), \(x+y<.737m\), and \(x+y\le.6a+.072a+2\le.674a\). Thus the new gates hold. Since \(xy-H+m\ge1.08Qm-1.043Qm+m>e\), test (M) gives \(.92 eY\le x+y\). This is impossible whether \(e=m\) or \(e=\lfloor.75a\rfloor\), since \(.92(.75a-1)>.674a\).

For \(m<.17a\) one has \(H<.089E,\ t=\lceil(H+.5a)/m\rceil<.523a<a-m\), and \(.5a\le e=tm-H<.67a\). The final full-plane test in the mixed proof gives \(.5(.411)aE<1.043(.17)aE\), impossible.

## \(E<2L\)

Here \(p<c,\ r>.99N\) as \(2L/N\le4/a\). With \(u=H-m\), long radial selections (1) strengthens in form to
\[
 j+\Delta\le u<1.043Ym,\qquad s=d-u+j.
\]
We recover both size bounds (2) of that proof. Otherwise, for \(X<1.1\), \(a-1-k\le\sqrt{1.043m}<.10m/X\) since \(m\ge150\). For \(X\ge1.1\), \(a-1-k\le1.043m/(b-a)<.012m/X\) since \(a\ge1000\). Subtracting this loss from \(n_1\) in (1) gives
\[
 X\delta/m>\begin{cases}.30&X\le4,\\ .68&4<X\le8,\\ .77&X>8.\end{cases}
\]
For the last two bounds use the more precise first-projection inequality.

Degree 14 suffices for normalized shadow growth. Indeed \(Z=a/X>50\). For \(X\le4\), \(\delta>.045 Z,\ Z\ge250\), and at \(Z=250\) even \(\binom{25}{14}>250^2 4^3\). For \(4<X\le8\), \(\delta>.102Z,\ Z\ge125\), and at \(Z=125\) even \(\binom{26}{14}>125^2 8^3\). Both binomial comparisons with \(N=Z^2 X^3\) persist by monotonicity of \(\prod_{j=1}^{14}(\lambda Z+j)/Z^2\) whenever \(\lambda Z>11\), by logarithmic differentiation. For \(X>8\), set \(V=Z\sqrt X=\sqrt{Za}>\sqrt{50000}\). We have \(\delta>(.77/9)V>19\), and \(N=V^6/Z^4\le V^6/50^4\). At \(V=\sqrt{50000}\), even \(\binom{33}{14}>50000^3/50^4\); the ratio to \(V^6\) increases since \(14\cdot19/33>6\). Hence \(\binom{\delta+14}{14}\ge N\) in all cases. Shadow growth gives
\[
 X\delta/m\le 15 X L H/(rm)< 15(2.043)(X+1)/(.99 a),
\]
contradicting each displayed lower bound by \(a\ge1000\) when \(X\le8\) and \((X+1)/a<.021\) otherwise. This proves the two size thresholds.

As before \(u=0\) gives the common tangent contradiction. Otherwise \(s>.920d\), since \(m/L<.076\). Consequently \(t=\lfloor(u+1)p/s\rfloor+1<4.54m+1\). This gives \(t<.69a\) for \(X\le8\), still within the short auxiliary submersion range, and \(t<.52\sqrt N\) otherwise. The long selection and sequential incidence proof is unchanged except in the final estimate: use \(b<a^2/50\) to bound the right side of (3) by
\((.016+.0676)a^2 b<.171a^2b\).
This proves the theorem with the stated coefficient. Lower third-axis ratios and smaller dimensions are not settled by this argument.
