# Every third dimension at large aspect with smaller quadratic constant

Let \(X=b/a\ge100\), and assume \(a\ge(41/4)X^2\). In strict H3, the original conclusion holds for **every** eligible \(c\).

If \(ac\ge50b^2\) use LINEAR_50. Otherwise \(ab/(L+c)>a/(52X)\ge(41/4)\cdot100/52>19\), so \(E\ge19L\), and in particular \(E\ge2L\). If now \(2ac\ge9b^2\), use COEFFICIENT_NINE_HALVES.

It remains to handle \(c<(9/2)X^2a\). Since \(X\ge100\), \((1+X)/X^2\le101/10000<.02\), hence
\[
 ab/(L+c)>a/((113/25)X)=T.
\]
The canonical size \(s\) as in QUADRATIC_ASPECT satisfies \(s\ge\lfloor T\rfloor\ge226\), and \(T<s+1\). Also \(L\le(101/100)Xa\) and \(X\le(113/25)T/(41/4)\). It follows that
\[
 L < \frac{101}{100}\frac{(113/25)^3}{(41/4)^2}(s+1)^3
   < (s-21)s(s-1).
\]
For the last comparison divide by \(s^3\), use the opposite monotonicities of the two sides and check \(s=226\) by exact integer cross-multiplication. The canonical positive branch now follows from G31 (including equality), and the strict negative branch from ZERO_GATE, which applies since \(s\ge100\). This is a composition of proved sufficient conditions, not an inference from random rank samples.
