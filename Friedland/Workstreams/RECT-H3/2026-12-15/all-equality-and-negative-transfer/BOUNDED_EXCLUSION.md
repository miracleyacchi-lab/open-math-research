# A uniform exclusion window for bounded Gale spaces

Use the notation and the contact–Macaulay inequality (4) in [BOUNDED_MACAULAY.md](BOUNDED_MACAULAY.md). For every strict RECT-H3 format, if the generic Gale space is contained in the rank-at-most-\(k\) locus and \(k\ge6\), then its swept-pair annihilator dimension satisfies
\[
                         d>\frac{4k-2}{3}.
\]
In particular, if \(p<c\), then \(p>(4k-2)/3\), since \(d=p\). This excludes an unbounded collection of ranks simultaneously, in both balanced and thin formats. It is not an upper bound on \(p\).

Put \(S=a+b\), \(L=S-2\), \(Z=ab-S\), and \(d_0=(4k-2)/3\). The right side of (4) is increasing in \(d\) because \(c-(2k+1)/3>0\). It is enough to show, assuming \(d\le d_0\), that the right side with \(d=d_0\) is strictly smaller than \(2kabc/(L+c)\le 2kr\). Denote this difference (real rank term minus right side) by \(G(a,b,c)\).

For fixed \(a,b\), \(G\) is concave in \(c\in[b+1,Z]\); it suffices to check the endpoints.

* At \(c=Z\), \(6G\) is the sum of \(24kZ/(ab-2)\) and
  \[
  6(2k-d_0)Z-3k(k+1)(S-2k)-2(2k+1)(k^2-d_0)-k(k-1).
  \]
  The displayed polynomial is increasing in each of \(a,b\ge k+1\): its derivative in \(a\) is \((4k+4)(b-1)-3k(k+1)\ge k(k+1)\), and symmetrically in \(b\). The quotient \(Z/(ab-2)\) also increases in each variable. At \(a=b=k+1\) we have \(Z/(ab-2)=(k^2-1)/(k^2+2k-1)>1/2\). The displayed polynomial there is \((k^2-27k-16)/3\), so \(6G>(k^2+9k-16)/3>0\).
* At \(c=b+1\), \(G\) is concave in \(a\in[k+1,b]\) (the nonlinear term is a positive multiple of \(a/(a+2b-1)\)). Write \(z=k-6\ge0,\ y=b-k-1\ge0\). At \(a=k+1\), \(18(k+2b)G\) expands to
  \[
  \begin{split}
  &15z^3+227z^2+1134z+1912\\
  &+(21z^3+371z^2+2160z+4204)y\\
  &+(18z^2+186z+492)y^2.
  \end{split}
  \]
  At \(a=b\), \(18(3b-1)G\) expands to
  \[
  \begin{split}
  &15z^3+227z^2+1134z+1912\\
  &+(18z^3+345z^2+2175z+4602)y\\
  &+(54z^2+666z+2088)y^2+(36z+216)y^3 .
  \end{split}
  \]
  Both are positive. The symbolic reproduction is in [check-endpoints.py](check-endpoints.py).

This contradicts (4). Together with the separate \(p\le k+1\) argument of [BOUNDED_MACAULAY.md](BOUNDED_MACAULAY.md), this sharpens the low end of the bounded branch, not a full exclusion. No Lean check or official submission.
