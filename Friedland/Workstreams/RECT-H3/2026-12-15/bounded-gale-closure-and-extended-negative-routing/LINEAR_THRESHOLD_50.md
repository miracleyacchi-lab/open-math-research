# Fractional pure arms: the threshold \(c\ge50b^2/a\)

Let \(X=b/a\), and use [fractional pure-arm interpolation](FRACTIONAL_PURE_ARM.md), including its estimate \(H\ge(1-2/a)EM_y/(b-1)\). In strict H3 the original tangent and grid conclusion hold under
\[
 X\ge11/10,\qquad a\ge1000X^2,\qquad c\ge50X^2a .
\]
This halves the third-axis threshold of that theorem for \(X\ge11/10\), without any bound on the Gale rank. The previous near-square statement remains separate.

Use the notation of CONTACT_PLANES and the fractional-arm theorem, including \(N,L,r,E,m,H,\delta\) and \(\Delta\). Assume a generic defect and \(E>L\). The case \(E=L\) is immediate as in CONTACT_PLANES. Write \(n=r+H\le N\). We have
\[
 r>.964N,\quad 1.998a\le L\le2Xa,\quad L/c\le.04/X,\quad \sigma/c<1.037 .
\]
Consequently \(H\le (1+.043/X)Em/L\) by (1) of CONTACT_PLANES: the excess in \((1+.043/X)(1-.04/X)\) is \(.003/X-.00172/X^2\), larger than \(\sigma/(cE)\). Also \((1+.043/X)/(1-2/a)\le1+.046/X\). Using fractional pure-arm interpolation and \((a-1)/L\ge.4995/X\), this gives \(M_y\le(1-.4535/X)m\). The first projection of the full Hessian kernel within the contact tangent has dimension at most
\[
 a-1-k\le\Delta/(b-a)\le m/(50X(X-1))\le .2m/X .
\]
Hence
\[
                          \delta>.253m/X .
\]
Here \(\Delta\le hm/c\) is valid in both \(p<c\) and \(p=c\) by (1) of CONTACT_PLANES.

The auxiliary submersion test holds for \(t\le a,e\le.75a\): \(R_0=r-t>.963N,\ R_0-e+1>.962N\), and the minimum matrix rank \(K>.8a\) since for \(k'\le.8a\) the rank-variety dimension is at most \(.96N\). The left side of that test exceeds \(1.539aN\), while the right side is at most \(1.5aN\).

If \(E\ge2L\), first \(m<.18a\). Otherwise \(\delta>.045a/X\); \(\delta^5/120>N\) follows from \(a^3\ge1000^3X^6\) and \(.045^5\,1000^3>120\). Set \(z=5\) in normalized shadow growth. It would give
\[
 .253rm/(6X)< LH\le Lrm/(c-L)\le \frac{2rm}{50X-2},
\]
impossible for \(X\ge1.1\). Thus \(H<.095 E\). In the plane test use \(M=m,\ t=\lceil(H+.5a)/m\rceil\); then \(t<.52a<a-m\) since \(H/m\le r/(c-L)\le a/(48X)\), and \(.5a\le e<.68a\). It gives
\[
 .5a(.405E)\le e(E-H-L+m)\le HL<1.043E(.18a),
\]
another contradiction.

Hence \(E<2L<c\); now \(p<c,\ H=E-p<2.086m,\ \Delta<1.002m\). If \(\delta\ge5\), choose \(z=\lceil(120n)^{1/5}\rceil\) so that \(z+1\le2.75X^{1/5}a^{2/5}\). The same inequality as in the fractional theorem gives
\[
 \delta \le (z+1)LH/n < [2.75\cdot2\cdot2.086/.964] X^{1/5}a^{-3/5}m <.19m/X .
\]
Thus \(\delta\le4,\ m<16X,\ H<34X\). If \(m\ge7\), \(m-\delta-\sqrt{1.002m}>0\), so take pure second-factor contact lines, \(t=H+\lceil .6a\rceil<a\), \(M=1\), and \(v=b-1\) in the plane test. Then
\[
 .6a(.966a)<e(E-H-b+2)\le H(b-2)<34X^2a\le.034a^2,
\]
impossible. Therefore \(m\le6,\ H\le12\). With the true left rank \(q\le H\), take \(t=\lfloor.7a\rfloor\) in the original dual line test. Exactly as in the fractional theorem \(d<48X,\ h/r<50X/E,\ c-w>.96r,\ H-m<hm/(c-w)<1\) (now \(L/r<2/(.964a)\)). Therefore \(H=m,\ j=\Delta=0,\ s=d\), and the common tangent theorem gives the final contradiction. This proves the stated band, not arbitrary formats.
