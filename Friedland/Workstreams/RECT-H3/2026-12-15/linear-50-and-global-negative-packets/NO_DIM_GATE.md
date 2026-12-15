# A long-axis theorem with no separate minimum dimension

**Theorem.** In strict rectangular H3, \(ac\ge300b^2\) alone implies the ordinary tangent and integer-grid conclusions. There is no separate bound on \(a\) or on a hypothetical Gale rank. The preceding long-selection proof gives \(ac\ge200b^2\) for \(a\ge1000\). These are two sufficient regions, not an unrestricted theorem.

**Proof.** If \(E\ge2L\), apply MIXED_HESSIAN at the earlier fixed snapshot (with its weaker bound \(ac\ge200b^2\)). Otherwise use the long radial proof here with the following changed numerical estimates. Write \(X=b/a,\ Z=a/X\). The original upper limit \(c<(a-1)(b-1)<ab\) implies \(a>300X\), hence \(Z>300\). We retain \(L/c\le .01/X,\ r>.99N\), (1), and \(H\le(1+.011/X)Qm\). Indeed the sharpened movement bound gives \(u<(c/(c-w))Ym\), and the lower \(a\) bound only affects the estimate for the first projection. Now \((a-1)/L>.498/X\), and
\[
 (1+.011/X)/(1-2/a) < 1+.023/X .
\]
Consequently \(n_1>.47m/X\) as before.

To prove (2) suppose its alternative lower threshold on \(m\) holds. For \(X\ge1.1\), \((a-1-k) \le \Delta/(b-a)<.034m/X\) by (1) and \(a>300X\). For \(X<1.1\), \(m\ge.15a>45X\), and \(\sqrt{1.02m}<.16m/X\) because \(1.02X/45<.16^2\). Thus in either case \(\delta>.31m/X\).

When \(X\le8\), \(\delta>.0465 Z\). At \(Z=300\), \(\binom{33}{20}>300^2\cdot8^3\); the ratio \(\prod_{j=1}^{20}(.0465 Z+j)/Z^2\) is increasing, by the same derivative argument on its first four factors. When \(X>8\), \(\delta>(.31/9)Z\sqrt X>.034 Z\sqrt X\). At \(Z=300,\ X=8\), \(.034 Z\sqrt{X}>28\), and \(28^{20}/20!>300^2\cdot 8^3\). The ratio of \((.034 Z\sqrt X)^{20}/20!\) to \(Z^2X^3\) increases in both variables. In both cases CONTACT_PLANES (2) applies at degree 20, with
\[
 \frac{\delta}{m}\le\frac{21 LH}{rm}
 <\frac{21\cdot2.026(1+X)}{.99Xa}
 < \frac{.31}{X}
\]
by \((1+X)/a<2/300\), a contradiction.

The relation construction is unchanged: \(m/L<.076\) still, hence \(s>.922d\) and \(t<4.43m+1\). In the short-selection case \(t<.67a\), and \(r-t>.987N\), \(r-2t+1>.985N\) give (10), since \(K>.8a\) as before and \(1.576>2\cdot.67\). For the long-selection case the same inequalities \(q<.31b,\ t<.52\sqrt N,\ M>.45a^2,\ N-R+a<2.57b\) hold: the bound on \(M\) follows for any \(a\ge300\) by \(\sum_{j=1}^a\min(j-1,.8a)\ge .48a^2-a\). The stronger dimensional bound \(b<a^2/300\) only decreases the right side of (3). In the \(u=0\) branch \(r>5L+11\) still follows from \(a>300\) and \(r>.99ab\), since \(L\le2b\). All geometric steps and the grid lift therefore follow unmodified.
