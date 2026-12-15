# Allowing full Gale support in the quadratic contact obstruction

In the aspect-independent quadratic contact obstruction the range can be extended from \(3/2\le Q\le\sqrt a/2\) to
\[
                 3/2\le Q\le a/20
\]
with the same \(a\ge100,\ b\ge4a\) and conclusion \(m+j>\min\{b/2,a^2/(128Q^2)\}\). The extension does not impose \(c>E\).

Indeed \(c>N/(Q+1/L)-L>18b\), using \(1/L<.01Q\) and \(L<1.25b\). Take \(S=\sum J_i\) and \(Z=S^\perp\subset W,\ y=E-H\), now possibly larger than \(p\). If \(p<c\) the previous movement argument is unchanged. If \(p=c\) then \(s=c-w\ge c-L>1\) so that \(\sum B_i=\sum J_i\) by non-equality-routing-and-bounded-obstructions/CONTACT_REFINEMENTS.md. Thus \(U_i\cap S=B_i\) in the original notation, and the radial cut parameters remain \(M=m+j,\ w=L-M,\ s_*=y-w\ge s>0\). Moreover the full-support vertical bound (contact-planes-and-global-negative-peeling/CONTACT_PLANES.md §1, before (2)) gives
\[
        (c-w)H\le rm-\nu-\sigma
          = cQm-\nu-\sigma(1-m/L)\le cQm .
\]
This gives \(H\le(1+1.5Q/a)Qm\) by the same \(w/(c-w)\) estimate, which uses only \(Q/a\le1/20\). From the line “Assume \(M\le\min(b/2,a^2/(128Q^2))\)” onward all estimates use \(y=E-H\), not equality with the original support; \(Q/a\le1/20\) suffices throughout. The arbitrary-space derivative lifting lemma is important here, since the original radial proof required \(p<c\). This is an all-support rank obstruction, not exclusion of large contact dimensions.
