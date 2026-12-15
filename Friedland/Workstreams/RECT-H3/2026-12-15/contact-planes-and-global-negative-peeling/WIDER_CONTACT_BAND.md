# Extending the contact-plane band to \(b\le6a/5\)

**Theorem.** In strict rectangular H3, every format with \(a\ge1000,\ b\le6a/5,\ c\ge100a\) has full original tangent span. No bound on the Gale ranks or restriction on \(E-L\) is imposed. This extends the \(b\le11a/10\) conclusion of [CONTACT_PLANES.md](CONTACT_PLANES.md). The gains are obtained by taking a smaller subplane of each mixed contact radical, and two-dimensional rather than one-dimensional pure contact subplanes. All common-contact and exact grid conclusions are those of that proof.

Use the notation there, in particular \(H=\dim\sum J_i\), \(n=r+H\), and \(\Delta=(a-1-k)(b-1-k)\). Its identities and (1), (2), (3) apply unchanged. If \(d=E-L=0\), conclude as there; assume a defect with \(d\ge1\), hence \(m\ge1\). Here
\[
 N\le1.2a^2,\quad 1.998a\le L\le2.2a,\quad r>.978N,\quad
 \Delta\le .012am,\quad H<1.024\,Em/L .
\]
The last bound follows from \(r/c=(E+\sigma/c)/L,\ \sigma/c<1.022,\ E\ge1998,\ c/(c-L)\le1/.978\). For every \(t\le a\) and \(1\le e\le .81a\) the auxiliary test holds: \(R_0=r-t>.977N,\ R_0-e+1>.976N,\ K>.84a\). Indeed the rank defect product at \(k'\le .84a\) is at least \(.0256N\), and \(2(.84)(.976)>1.62\).

First \(m<.276a\). Otherwise
\[
 \delta/m\ge1-\sqrt{(.2/.276)^2+.048/.276}>.163 .
\]
Thus \(\delta>.044988a\) and \(\binom{\delta+6}6\ge\delta^6/720>1.2a^2\ge n\) for \(a\ge1000\) (also \(n=r+H\le N\)). But normalized growth would give \(.163rm/7<LH\le (2.2/97.8)rm\), impossible. In particular \(H<.142E\).

If \(E\ge2L\), take generic subplanes \(M=\min(m,\lfloor a/100\rfloor)\) of the \(J_i\), and set \(t=\lceil (H+.8a)/M\rceil\) so that \(.8a\le e=tM-H<.81a\). If \(M=m\) then \(t<.814a\), since \(H/m\le r/(c-L)\le(1.2/97.8)a\). Otherwise \(M\ge.009a\) and \(H<.142 E\le .142(1.2)(2.2)a^2/100\), so \(t<.51a\). Both bounds imply \(t\le a-M\). The mixed plane test then forces
\[
 .8a(.358E)< e(E-H-L+M)\le H(L-M)<1.024 E m< .283 aE,
\]
contradicting \(.8\cdot .358=.2864\).

So \(E<2L<c\), whence \(p<c\), \(H=E-p<2.048m<.566a\) and \(\Delta<1.002m\) as in CONTACT_PLANES. For \(\delta\ge4\), choose \(z=\lceil(24n)^{1/4}\rceil\); \(z+1\le2.383\sqrt a\) since \(n\le1.2a^2\). Growth gives
\[
 \delta < \frac{2.383\cdot2.2\cdot2.048}{.978\sqrt a}\,m<.35m .
\]
If \(m\ge8\), it follows in all cases that \(\delta\le m/2\). The pure second-factor subspace then has dimension at least \(m-\delta-\sqrt{\Delta}>1\) (use \(m/2-\sqrt{1.002m}>1\) at \(m=8\) and monotonicity). Take \(M=2\) there and \(t=\lceil(H+.8a)/2\rceil<a\). Then \(.8a\le e<.802a\), and (3) requires
\[
 .8a\big((1-.142)E-b\big)
 < e(E-H-(b-1)+2) \le H(b-3)< .142Eb .
\]
The first left expression already exceeds the last: by \(b\le1.2a\), their difference divided by \(a\) is at least
\(.516E-.8b\ge.516a-.284b-1.032>0\).
This is a contradiction.

Hence \(m\le7\) and \(H\le14\). As before a general left relation has span \(1\le q\le H\). The ordinary dual test with \(t=\lfloor .7a\rfloor\) gives \(d\le q+(qL-t)/(t-q)<59\), because \(t-q\ge .685a\). Then \(h/r<(d+2)/E<61/E\), \(c-w>.96r\), and \(H-m<hm/(c-w)<427/(.96E)<1\). Hence \(H=m,\ j=\Delta=0\), and \(s=d\). The common tangent theorem excludes the resulting nonzero \(P^\perp\subset\bigcap_iK_i^\perp\), since \(r>5L+11\). This completes the enlarged band.
