# Quadratic aspect suffices for every allowable third dimension

**Theorem.** In strict rectangular H3, put \(X=b/a\). If
\[
             a\ge\max\{700X^2,\ 3120X\},
\]
then **every** eligible \(c\) satisfies the original H3 conclusion. This replaces the cubic aspect growth of ALL_C_UNIFIED by quadratic growth and removes any split by parity, near-square shape or critical-rank surplus in this region.

**Proof.** If \(ac\ge50b^2\), use LINEAR_50, applicable because \(a\ge3120X\ge1000\). Otherwise
\[
             \frac{ab}{L+c} > \frac{a}{52X}=T
\]
as \(L+c<(1+X+50X^2)a\le52X^2a\). Let \(s\) be the greatest integer at most \(a-1\) such that \(f(s)=s(L-s+1)\le E\). This \(s\) exists and \(s\ge\lfloor T\rfloor\ge60\): indeed \(E=\lfloor abL/(L+c)\rfloor\ge\lfloor T\rfloor L\), and \(1\le \lfloor T\rfloor<a-1\). The sequence \(f\) is strictly increasing up to \(a-1\), and \(E\le f(a-1)\) because \(R\ge b\). Equality is already covered, so every remaining \(E\) is strictly in the canonical adjacent layer.

If \(E\le sL\), apply the canonical positive theorem G31 (or its included G24–G27 for \(s\ge60\)). If \(E>sL\), use WIDE_FREE. Its sufficient cubic bound is automatic: \(T<s+1\) and \(700X^2\le a=52XT\) imply \(X<52(s+1)/700\). Therefore
\[
 L\le 2Xa=104X^2T
 < \frac{281216}{490000}(s+1)^3
 < (s-22)s(s-1).
\]
For the last strict inequality, after division by \(s^3\) the left factor decreases and the right factor increases for \(s\ge60\). At \(s=60\), the exact comparison is
\[
 281216\cdot61^3<490000\cdot38\cdot60\cdot59 .
\]
Thus the complete strict negative interval also follows, with the original grid conclusion of the constituent theorem. No finite sample or presumed full path rank is used. The result does not prove arbitrary aspect ratios below the displayed size.
