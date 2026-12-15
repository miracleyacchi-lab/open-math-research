# Wider high-third-axis band, with all deficits and all Gale ranks

Put \(N=ab,\ L=a+b-2,\ r=\lceil abc/(L+c)\rceil,\ E=N-r\) and \(d=E-L\) in strict rectangular H3. The full original tangent map is surjective whenever
\[
 a\ge 10^6,\qquad 0\le b-a\le \sqrt a/6,\qquad c\ge100\,a^{3/2}.
\]
This replaces the earlier numerical conditions \(b-a\le\sqrt{a}/100,\ c\ge1000a^{3/2},\ d\ge3\). There is no restriction on the Gale rank, nor on \(d\).

The strict upper bound for \(c\) gives \(E=\lfloor NL/(L+c)\rfloor\ge L\). If \(d=0\), each \(K_i=0\) by the independent radial evaluations in the quotient by its own pair tangent; Gale injectivity is immediate. Assume a generic defect and \(d\ge1\). Put \(x=\sqrt a\ge1000\). Then
\[
 N\le 1.01a^2,\quad L\le2.01a,\quad r>.999N,\quad E<.021ax<c,
\]
so \(p<c\). We retain all notation and identities of the [original band](../non-equality-routing-and-bounded-obstructions/ALL_RANKS_BAND.md): \(D=E-p,\ w=p-s,\ \alpha=h/(c-w),\ \Delta=(a-1-k)(b-1-k),\ n=N-p\), and \(m=L-w-j\). Here \(m\ge1\). Specifically
\[
 D-m\ge j+\Delta,\qquad (c-w)(D-m)+\nu+\sigma+w\Delta\le hm ,
\]
so \(0\le D-m<\alpha m\) and \(D<(1+\alpha)m\). Uniformly \( \alpha\le N/(c-L)<.0102x,\ 1+\alpha<.0112x\).

Write \(\delta=\rho-s\). As before,
\(\delta\ge m-(b-a)-2\sqrt{\alpha m}\).
For \(\delta\ge4\), take \(z=\lceil(24n)^{1/4}\rceil\), so \(z+1\le3x\). The vertical shadow bound gives
\[
 \delta n/(z+1)\ \le\ L(1+\alpha)m,\qquad
 2L(1+\alpha)(z+1)\le .135072a^2<.999N<n.
\]
Thus \(\delta<m/2\), and the same threshold argument gives \(m\le\max\{6,4(b-a),64\alpha\}\). It follows that \(m\le(2/3)x\) (since \(64\cdot.0102<2/3\)), and \(D<.00747a\).

Let \(t=\lfloor4a/5\rfloor\). Because \(R=r-t>.99N\), the minimum rank parameter in the [dual submersion test](../non-equality-routing-and-bounded-obstructions/DUAL_SUBMERSION.md) is \(K>.9a\). For every \(1\le q\le D\) we have \(t-q>.79a\), \(R-(t-q)+1>.98N\); the left side of that test is \(>1.764aN\), whereas its right side is \(<1.6aN\). Apply it to the actual left Gale rank \(q\) to obtain
\[
 d\le q+(qL-t)/(t-q)<4q\le4D<.02988a.
\]
Now \(hE=rd+\sigma,\ \sigma<L+c<2r\) give \(h/r<(d+2)/E<.0151\) using \(E\ge2a-2\). Hence \(c-w\ge r-h-L>.98r\), and \(\alpha<(d+2)/(.98E)<.016\). Feeding this into the threshold again gives \(m\le(2/3)x,\ D<.678x,\ d<2.712x\). Therefore
\[
 \alpha<(d+2)/(.98E)<1.386/x,\qquad D-m<.924<1 .
\]
Integrality forces \(D=m\), so \(j=\Delta=0\) and \(s=d=\dim K_i\). Thus \(K_i\subset P\) at every mark. Since \(p<E\) (the left nullity is positive and its nonzero labels lie in \(P^\perp\)), \((W/P)^*\) gives a nonzero direction common to all \(K_i^\perp\). The [common tangent theorem](COMMON_TANGENT.md) excludes this for \(d\ge1,\ r>5L+11\); the latter inequality follows here from \(r>.999N,\ a\ge10^6\). This contradiction completes the claimed band.
