# Quadratic width above the first Fourier center (M)

Keep the strict H3 domain and set \(d=E-L\), \(k=1\), \(d=b-1+\delta\),
\(1\le\delta\le a-4\), \(\alpha=a-1-\delta\), \(C=a-3+\delta\),
\(G=a-4,\ f=\delta+2,\ T=2c-r\). Assume \(b\ge2a^2\).
If \(\alpha\mid L\) or \(\sigma\ge2a(\alpha-1)\), the actual tangent map has full rank.
In particular all but the largest admissible \(c\) at each such \(d\) are covered, without any congruence.

Use the proof of [the above-center local incidence theorem](ABOVE_CENTER.md) with a cheaper bound on its large-common-zero subcase. For positive \(e\le p=\lfloor(\alpha-1)/2\rfloor\), choose \(u=\lceil Le/\alpha\rceil,\ n=2u-e\). Then \(u/e>2a\). Its large-zero inequality in the only subcase needing the quartic width follows directly:
\[
   f(G+1)e\le (a-2)(a-3)e
           <(a-4)(2a-1)e<G(u-e)\le T_{\rm graph}-z.
\]
Here \(T_{\rm graph}=G(u-e)+u\), and the strict polynomial inequality is true for all \(a\ge5\), since its difference is \(a^2-4a-2>0\). All other local requirements hold: \(n\le fu\), \(n\ge fe\) and \(n\ge3e\), since \(f\le a-2\) and \(u/e>2a\); also
\[
 n < Ee/\alpha+2\le b-b/\alpha+C/2+2<b
\]
by \(C\le2a-7\) and \(b/\alpha>2a\). The zero part with \(u=1,n=2\) is allowed in the local proof (its large-zero case uses \(u-z\ge(G+1)e=0\) with no width restriction). The critical interval implies \(1\le T<\alpha(a-2)/2\); the upper bound uses \(r/E<(a-2)/2\), and the lower bound follows from \(T+1>(r-1)(\alpha-1)/(E+1)\ge1\), as \(\alpha\ge3\), \(r-1\ge2b\), and \(E+1<4b\). Because \(p\ge\alpha/4\), at most \(2a\) positive parts suffice, each producing at most \(\alpha-1\) loss in the numerator. Therefore the stated divisibility or slack conditions give \(\sum u\le c\) by \(\alpha c-LT=\sigma\). Add the zero parts to attain exactly \(c,r\). This produces full actual rank, and hence an integer witness by the pinned interpolation bridge.

For fixed \(a,b,E\), decreasing an admissible \(c\) by one adds \(E\) to slack. For every nonfinal \(c\), \(\sigma\ge E>2a(\alpha-1)\) since \(E\ge2b\), \(b\ge2a^2\). No claim is made about every maximal value of \(c\) at the quadratic width.
