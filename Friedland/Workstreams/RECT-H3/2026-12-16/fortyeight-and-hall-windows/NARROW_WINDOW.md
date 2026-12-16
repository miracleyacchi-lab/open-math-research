# Removing the aspect restriction from the Hall window

**M+C.** In strict H3 with \(a\ge25,\ b\ge a,\ t=c-L\ge5\), the tangent and integer conclusions hold if **either**
\[
            3t\le b\quad\text{or}\quad t^2+(a+3)t\le2(a-7)L.       \tag{W}
\]
In particular \(t^2\le ab\) is sufficient. This composes HALL_WINDOW with an analytic envelope and a finite integer replay, not a claim that all \(t\) are covered.

**M.** It remains to consider \(a\le b<4a\). Here \(3t\le b\) implies \(t^2<ab\), which implies the quadratic test by the bound in HALL_WINDOW. Let \(T\) be the largest integer satisfying the quadratic test; \(T<L\) by substituting \(L\). Thus \(2L+t<3L\le6b\). Write
\[
 E=\left\lfloor\frac{abL}{2L+t}\right\rfloor,\quad
 f(j)=j(L-j+1),\qquad u=\max\{1\le j<a:f(j)\le E\}.
\]
For \(c>L\), \(E<ab/2<f(a)=a(b-1)\), so \(E<f(u+1)\). The canonical theorem (2026-12-15/all-canonical-positive-budgets/PROOF.md at e4a9da0519249347ba7059daf27d2121e06b2634) gives full actual rank and the integer conclusion if \(E\le uL\). In particular if \(1\le j<a,\ E\ge f(j)\) and \(j(j+1)\ge L\), then \(u\ge j\), hence \(E<f(u+1)=uL+L-u(u+1)\le uL\), as needed.

For \(a\ge187\) use \(j=\lfloor a/6\rfloor\). We have \(E\ge jL\ge f(j)\) and \(j(j+1)>(a/6-1)a/6>5a>L\).

**C.** Run python3 hall_window.py (standard library, assertions enabled), and compare with hall_window.log. All calculations use arbitrary-precision integers.

* For \(48\le a\le186\), the replay verifies at each of 48,789 pairs that \(1\le j<a,\ j(j-1)<L\le j(j+1)\) and \(abL\ge(2L+T)f(j)\). The latter implies \(E\ge f(j)\) throughout \(5\le t\le T\).
* For \(25\le a\le47\), the replay tests every \(5\le t\le T\) explicitly, always with \(a\le b<4a\). Of 161,137 triples, 156,642 use the canonical criterion above, 4,489 use \(h=2\) in HALL_WINDOW §1 and six use \(h=3\). In the latter two cases set \(Z_g=\max(0,X_g)+\lfloor(g+1)z/a\rfloor-\lfloor gz/a\rfloor\) where \(z=\sum_i S_i-\sum_g\max(0,X_g)\ge0\). Each accepted shift checks all the sender, slot and cyclic interval tests, including successor feasibility and the explicit packet-length bound. In the interval loop the initial deficit subtracts the \(h-1\) preceding supplies, then one demand and its signed matching supply are accumulated at a time. The log includes the SHA256 of the ASCII lines of all accepted Hall tuples in order, not a hash of a random sample.

The computational part certifies only hypotheses of the cited mathematical constructions. In particular no success of an integer allocation without the physical receiver conditions is used to infer a tangent rank.
