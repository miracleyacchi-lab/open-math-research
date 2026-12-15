# An infinite simultaneous rounding obstruction (M, to the construction only)

Let \(m\ge11,\ m\equiv3\pmod4,\ a=m+1\), and set \(D=m(m+1)(m-2)/4\).
Choose the least \(b\equiv2\pmod m\) with \(2b+m-2\ge D\).
Put \(E=2b+m-2,\ L=b+m-1,\ r=ab-E\), and
\(c=(m-1)b/2+(m^2-3m)/4\).
These are strict H3 formats with \(d=b-1\), \(b\ge a^2\), and \(c\) the largest value at this \(E\).
Their \(k=1\) exact-incidence disjoint Fourier blocks cannot meet the third-axis budget even with optimal rounding. This is not a counterexample to H3.

Indeed
\[
       rL/E=(m-1)b/2+(m^2-3m+4)/4-D/E .
\]
Both terms of the base (before subtraction) are integers, since \(m\equiv3\bmod4\), and \(0<D/E\le1\). This gives the indicated \(c=\lfloor rL/E\rfloor\), with \(\sigma=E-D\in[0,2m)\). The real lower endpoint for \(b\) is at least \(a^2\): multiplying its difference from \(a^2\) by 8 gives \(m(m-11)(m+2)\ge0\). Now \(b<c<m(b-1)\) follows from the displayed formula and \(b\ge a^2\). Also \(\sigma<c+L\) by \(b\ge a^2\), so \(r-1<abc/(L+c)\le r\), as required.

In the exact-incidence local block test at \(d=b-1\), \(\alpha=m\) and \(u\ge\lceil Le/m\rceil\), \(n=2u-e<b\). The inequalities imply \(Ee\le mn<mb\) and hence \(e\le p=(m-1)/2\), because \(E>2b\). A positive part therefore loses \(m-e\) in the ceiling numerator, since \(L\equiv1\bmod m\). The total \(T=2c-r=mp-2\) needs at least \(m\) positive parts: \(T>(m-1)p\) since \(p\ge5\). Their total numerator loss is at least \(m^2-T=(m^2+m+4)/2>2m>\sigma\). Thus no disjoint partition of this construction can work. This proof excludes the whole class of such block assignments, not just one greedy allocation.
