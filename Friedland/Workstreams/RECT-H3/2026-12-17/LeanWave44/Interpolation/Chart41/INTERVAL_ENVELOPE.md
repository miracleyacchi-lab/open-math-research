# Two consecutive owner discounts: exact integer optimization

**Status.** Mathematical argument (M), using the two actual tangent-packet constructions named below. This is not a report that all the corollaries have been Lean-checked. The optimization is exact for this pair of packet families only, not a necessary condition for H3.

## Prices and the rank statement

Write \(L=a+b-2\), \(R\le ab\), \(E=ab-R\), and \(G=jL-E\). The intended application is the critical \(R=\lceil abc/(L+c)\rceil\). For this section take
\[
 j\ge2,\qquad a\ge j+1,\qquad 2\le P<Q,\quad Q\ge6,\qquad j(Q-1)+1\le b,
\]
and suppose
\[
 GP\ge(j-1)L,\qquad GQ\ge jL.                                    \tag{1}
\]
All symbols are integers. By the prices themselves, \(G>0\).

* Type 0: for each \(x\in[P,Q]\), an actual packet of width \(x\) and owner count \(jx-(j-1)\) follows from `Dual.single_interval` in `PairDualPrices39`.
* Type 1: an actual packet of width \(Q\) and owner count \(jQ-j\) follows from `Discount.packet` in `PairFamilyChart39`; the seed is the full transpose-kernel argument in `PairFamilyReal39`, not a dimension heuristic.

Indeed, (1) is the two ambient volume tests at the left edges of the two width intervals; the type-0 price only improves as its width increases. The hypotheses on \(a,b\) dominate the seed heights. Both types use the **same** ambient \(R\). The checked `Fits.add`, `Fits.copies`, `Fits.grid` interface joins genuine tangent packets and descends to the required bounded integer grid. It is essential to apply this actual join, not just add dimensions.

## No search over the multiplicities

Set \(t=Q-P>0\) and \(d=Q-jt=jP-(j-1)Q\), allowing negative \(d\).
For \(N\) packets, of which \(m\) have type 1, the possible total widths form precisely the integer interval
\[
 [PN+tm,\ QN].
\]
In fact the \(N-m\) independently chosen type-0 widths contribute every increment from zero through \(t(N-m)\), by successively increasing each by at most \(t\). The total price is \(jc-((j-1)N+m)\). Thus a fixed \(N\) works precisely when
\[
 PN\le c\le QN,
 \qquad (jc-R)t+dN\le c.                                         \tag{2}
\]
For sufficiency let \(m=\lfloor(c-PN)/t\rfloor\). The width bounds imply \(0\le m\le N\), and the second inequality is equivalent to \(jc-R-(j-1)N\le m\). Necessity follows by multiplying that latter bound by \(t\) and using \(tm\le c-PN\). This proof includes zero counts, with the empty packet list contributing zero width and zero owners.

The best choice in (2) is \(N=\lceil c/Q\rceil\) for \(d\ge0\) and \(N=\lfloor c/P\rfloor\) for \(d<0\): the feasible integers are exactly the integers between those endpoints, and the second left side is affine in \(N\). Hence a single signed integer inequality and the width check suffice. There is no gcd assumption or independent congruence search on owner counts.

## Three entire price layers

In addition assume \(b<c\) and \(-1\le d\le1\). The interval for \(N\) is nonempty. Indeed \(N_0=\lceil c/Q\rceil\ge j\): for \(d=0,1\) one has \(Q\ge j\); for \(d=-1\) one has \(Q\ge j-1\); in all cases \(c\ge j(Q-1)+2>(j-1)Q\). Thus \(QN_0-c\le Q-1\le jt\le tN_0\), giving \(PN_0\le c\).

* If \(d=0\) or 1, it suffices that \((jc-R)Q\le jc\). Multiply by \(t/Q\). Since \(jt=Q-d\), the result is \((jc-R)t\le c-dc/Q\). The integral left side lies below \(c-d\lceil c/Q\rceil\) for these two values of \(d\), exactly (2).
* If \(d=-1\), it suffices that \((jc-R)P\le(j-1)c\). Here \((j-1)t=P+1\), so \((jc-R)t\le c+c/P\). Integrality gives \((jc-R)t\le c+\lfloor c/P\rfloor\), again (2).

For the actual critical rank, \(cE\le RL\). It follows that **the following exact layers need neither a divisibility condition on \(c\) nor a slack assumption**:
\[
\begin{array}{c|c|c}
Q & P & E/L\\\hline
jt+1 &(j-1)t+1& j-j/(jt+1)\\
jt   &(j-1)t  & j-1/t\\
jt-1 &(j-1)t-1& j-(j-1)/((j-1)t-1).
\end{array}
\]
Indeed in the first two rows \(GQ=jL\) implies \(GP\ge(j-1)L\) by \(d\ge0\), and in the last \(GP=(j-1)L\) implies \(GQ\ge jL\) by \(d<0\). The two sufficient inequalities just proved follow upon multiplying \(cE\le RL\) by the respective denominator. All original lower bounds on \(P,Q\) and the width capacity \(b\ge j(Q-1)+1\) still apply. The hypothesis \(a\ge j+1\) follows on these exact layers for strict H3: \(E/L\le ab/(L+c)<a/2\), whereas \(E/L\ge j-1\), so \(a>2j-2\).

For example \((a,b,c)=(7,88u+79,136u+117)\) for every natural \(u\) has \(R=374u+322\), \(E=242u+231\), \(L=88u+84\) and \(E/L=11/4\). Here \(j=3,t=4\) in the middle row. To check the ceiling, \(4R-11c=1\) gives \(0\le RL-cE=L/4<L+c\). The strict domain and the packet bound \(b\ge34\) are immediate. In particular \(c\equiv1\pmod4\), and \(R\) is coprime to \(c\); small-denominator divisibility in the third coordinate alone cannot explain this application.

## Boundaries and remaining work

Outside these three rows use (2) with the actual prices, which may or may not hold. More generally for any integer gap \(G>0\), one can choose \(P=\max(2,\lceil(j-1)L/G\rceil)\), \(Q=\max(6,\lceil jL/G\rceil)\), subject to \(P<Q\) and the size gates. The argument does not assert that these gates or (2) are automatic for the entire official proposition. No independently verified global `PaperInputs` assembly follows here.
