# Adjustable aspect-ratio exclusion and the residual near the first gap

Work in strict rectangular H3. Write \(X=b/a\). Use CONTACT_PLANES.md and FRACTIONAL_PURE_ARM.md with their stated notation and dependencies. This result is independent of any proposed negative-transfer construction.

**Theorem.** Fix any integer \(z\ge10\). Suppose
\[
       a\ge100z\,X^{(z+1)/(z-2)},\qquad
       c\ge\max\{100,6(z+1)\}\,X^2 a .                            \tag{C}
\]
Then the original full tangent sum and its integer-grid consequence hold unless
\[
                   a/(4z)<d=E-L<10zX^2 .                        \tag{7}
\]
Even inside (7), any defect under (C) must have
\[
 X>1.1,\quad E<2L,\quad p<c,\quad j=0,\quad k=a-1,\quad
 1\le\delta< z,\qquad m<2.71zX,\quad H<5.54zX .
\]
For \(X\ge4\), every nonzero matrix of the radial annihilator \(W\) then has rank at least \(a-1\). None of these remaining necessary conditions is a proof of a defect.

Here \(z\) is a free proof parameter, not a factor vector. For instance \(z=15\) allows \(a\ge1500X^{16/13},\ c\ge100X^2a\); the growth exponent \(16/13\) replaces 2 away from the indicated deficit interval. Even taking \(z=\lceil3\log X\rceil+10\) and \(a\ge100\exp(1)zX\) suffices for the first inequality by \(X^{3/(z-2)}\le\exp(1)\), with natural logarithms. Thus (C) allows nearly quadratic second-axis growth in \(a\), subject to the stated restrictions on \(c,d\).

## Proof

If \(X\le1.1\), use CONTACT_PLANES.md, and if \(d=0\) use the zero-kernel case. Suppose a defect exists. The estimates through (6) in FRACTIONAL_PURE_ARM.md remain valid: they require only \(a\ge1000X,\ c\ge100X^2a\). Indeed \(1.021/E\le1.021/(1.998a)<.00052/X\) and \(2/a\le.002/X\) suffice for its two ratio bounds. In particular
\[
 r>.979N,\quad H\le1.022 Em/L,\quad \delta\ge .37m/X.
\]
The auxiliary submersion test is available for \(t\le a,\ 1\le e\le.75a\).

**Large radial quotient.** If \(E\ge2L\) and \(m\ge.12a\), we have \(\delta>.04a/X\). Then
\[
 \frac{\delta^z}{z!\,N}>
 \frac{(.04)^z a^{z-2}}{z^z X^{z+1}}\ge
 \frac{4^z}{10^4 z^2}>1;
\]
the last ratio exceeds one at 10 and increases. In (2) of CONTACT_PLANES.md take degree \(z\). Using (1) there,
\[
 \frac{.37}{X}\le\frac{\delta}{m}\le
 (z+1)\frac{L}{c-L}\le
 \frac{2(z+1)}{(6(z+1)-2)X}<\frac{.37}{X},
\]
a contradiction. So \(m<.12a\). The large-quotient mixed-plane step of FRACTIONAL_PURE_ARM.md now applies verbatim: \(H<.062E\), \(t=\lceil(H+.5a)/m\rceil<.512a\), and (3) forces \(.5(.438)aE<1.022(.12)aE\), impossible.

**Small radial quotient.** We have \(E<2L<c,\ H=E-p<2.044m,\ \Delta<1.002m\). If \(\delta\ge z\) take degree \(v=\lceil(z!n)^{1/z}\rceil\) in the normalized shadow. Since \(v+1\le1.2zN^{1/z}\), equations (1),(2) give
\[
 \frac{\delta}{m}\le\frac{(v+1)LH}{mn}
 <5.02 zX^{1/z}a^{-(z-2)/z}
 \le\frac{5.02}{100X}(100z)^{2/z}<.21/X .
\]
Here \((100z)^{2/z}\le1000^{1/5}<4\) by monotonicity for \(z\ge10\). This contradicts (6). Hence
\(1\le\delta<z,\ m\le X\delta/.37<2.71zX,\ H<5.54zX\).
In particular \(H<.0554a\). The sharper pre-discarded vertical shadow bound in the \(p<c\) case gives \(rj\le LH\); using \(L\le2Xa\) and \(r>.979 Xa^2\) forces \(j=0\). Also
\[
 a-1-k\le\Delta/(b-a)< 1.002(.0271)/(X-1)<1,
\]
so \(k=a-1\).

If \(d\le a/(4z)\), then \(h/r<(d+2)/E\le.27/(zX)\) and \(c-w>.97r\) since \(L/r<2/(.979a)\). Movement gives
\[
 0\le H-m< hm/(c-w)<.27(2.71)/.97<1.
\]
Thus \(H=m\), giving the common tangent contradiction in CONTACT_PLANES.md.

If \(m\ge1.3z\), then \(m-\delta-\sqrt{1.002m}>0\): at \(m=1.3z\) one has \((.3z+1)^2>1.002(1.3z)\) for \(z\ge10\), and the lower bound increases thereafter. Take a pure second-factor line and apply (3) with \(t=H+\lceil.7a\rceil<a,\ M=1,\ v=b-1\) in the notation of that test. Since \(E-H-b+2=a+d-H>d\), this yields
\[
 .7a d < H(b-2)<5.54z X^2 a,
\]
so \(d<10zX^2\). Otherwise \(m<1.3z\), so \(H<2.66z\). Take \(t=\lfloor.7a\rfloor\) and the true left rank \(1\le q\le H\) in the dual line test. We have \(t-q>.672a\) as \(a\ge100z\). Then
\[
 d\le q+(qL-t)/(t-q)
 <2.66z\left(1+\frac{1+X}{.672}\right)<10zX^2.
\]
For the last inequality divide by \(zX^2\) and use \(X>1.1\). This proves (7).

Finally \(10zX^2\le.1b\) by (C), so for \(X\ge4\),
\(E<L+.1b<2(b-a+2)\). Hence \(r\ge(a-2)(b+2)\), and the rank dimension count of DUAL_SUBMERSION.md excludes all nonzero matrices of rank at most \(a-2\) through the \(r\) general pairs. The integer grid conclusion on the excluded region follows exactly as in CONTACT_PLANES.md. This is a paper proof, not a finite extrapolation or a full solution of the remaining interval.
