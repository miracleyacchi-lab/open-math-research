## 6. Worked example and strict improvement over a quadratic gate

For \((a,b,c)=(610,610,642)\), \(L=1218\),
\(ab=200(L+c)+100\), so
\[
 n=200c+\left\lceil\frac{64200}{1860}\right\rceil=128435,\quad
 k=200,\quad y=35,\quad d=65.
\]
The bounds \(200\ge3\cdot65\) and \(2L=2436\le200\cdot65\)
hold, whereas the additional arithmetic test
\(6k-2\ge d(\lceil d/4\rceil+2)\) would fail:
\(1198<1235\). This compares two sufficient tests, not all known proofs.

More generally take an integer \(u\ge1\), set
\(K=2u^2,\ a=b=3K+u,\ c=3K+4u+2\). Then \(b<c<(a-1)(b-1)\)
(since \(c\le2a\) and \(a\ge7\)), \(L=6K+2u-2\), and direct expansion
gives \(ab-K(L+c)=u^2\). Thus
\[
 y=\left\lceil\frac{cu^2}{L+c}\right\rceil\le u^2<c,\qquad
 k=K,\qquad d=u^2-y .
\]
Since \(2c>L\), \(d<2u^2/3=K/3\).
Also \(c/(L+c)\to1/3\), so \(d/K\to1/3\) and \(L/K\to6\).
Consequently (1) holds for every sufficiently large \(u\), while
\(d(\lceil d/4\rceil+2)/(6k-2)\to\infty\):
the quadratic test fails along an unbounded family, even with even \(a\)
by taking even \(u\).
