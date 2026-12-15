# Full third-axis coverage in a growing aspect range

Write \(X=b/a\). In strict rectangular H3, **every** eligible \(c\) satisfies H3 if either
\[
1\le X\le11/10,\quad a\ge22500
\qquad\text{or}\qquad
X\ge11/10,\quad a\ge6400X^3.
\]
No parity, integrality of ratios, or restriction on \(c/L\), \(E-f(t)\), or the Gale ranks is imposed.

**Proof.** If \(c\ge100a\) in the first case, invoke CONTACT_PLANES. If \(c\ge50X^2a\) in the second, invoke LINEAR_THRESHOLD_50 (its lower bound \(a\ge1000X^2\) is implied). Otherwise it suffices to show
\[
\frac{ab}{L+c}\ge\sqrt L+4 .
\]
In the first case this quotient exceeds \(Xa/(101+X)\ge a/103\). Since \(L<2Xa\), a tighter estimate is
\[
 \frac{Xa}{101+X}
 \ge \sqrt{2Xa}\,\frac{\sqrt{Xa}}{103\sqrt2}
 \ge \sqrt{2Xa}\,\frac{10500}{10197}
 > \sqrt{2Xa}+4.
\]
Here \(\sqrt{Xa}\ge150\), \(\sqrt2<99/70\), and \(303\cdot150>4\cdot10197\). In the second case \(L+c<52X^2a\), so the quotient exceeds \(a/(52X)\), whose ratio to \(\sqrt{2Xa}\) is \(\sqrt{a/X^3}/(52\sqrt2)>14/13\) by \(\sqrt2<10/7\). The excess over \(\sqrt{2Xa}\) is greater than \(80/13\).

Set \(h=\lceil\sqrt L\rceil+3\). Then \(h^2-5h+1\ge L+\sqrt L-5\ge L\), and \(h\ge21\); also \(h\le a-1\) since \(ab/(L+c)<a\). With \(E=\lfloor abL/(L+c)\rfloor\) we have \(E\ge hL\ge f(h)\). Let \(t\) be the greatest index at most \(a-1\) with \(f(t)\le E\). This increasing sequence reaches \(f(a-1)=(a-1)b\ge E\), since \(R\ge b\). If \(E=f(t)\) use the established equality theorem. Otherwise \(t<a-1\), \(t\ge h\), and the canonical bound gives
\[
0<E-f(t)\le L-2t-1\le t(t-7).
\]
The last inequality is \(L\le t^2-5t+1\), inherited from \(h\). Thus G23 closes every remaining \(c\). The proof invokes only previously proved paper theorems; no finite check is used for the unbounded ranges.
