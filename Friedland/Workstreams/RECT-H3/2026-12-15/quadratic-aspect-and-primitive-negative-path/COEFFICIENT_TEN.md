# Coefficient 10 for aspect at least four, with an all-c corollary

Use the notation, pinned dependencies and relaxed mixed rectangle gates from the 9/2 theorem. Work in strict rectangular H3. If
\[
                       a\ge1000,\qquad X=b/a\ge4,\qquad
                       ac\ge 10b^2,\qquad E\ge2L,
\]
then H3 follows, without further aspect or rank conditions.

Here \(Q\le a/(10X)\), \(a\ge20X\), \(L\ge(1+X-.002)a\), \(L/c\le.125/X\), \(r>.96969N\), and \(D=H\) in the mixed test (M). The same rounding calculation as the 9/2 theorem yields
\[
 H\le(1+.132/X)Qm\le1.033Qm,\qquad
 n_1>.56m/X,\qquad n_2>.788m.
\]
For the first use \(1+\sigma/(cE)<1+.000516/X\) and \((1+.132/X)(1-.125/X)>1+.0028/X\). For the second and third, use the two orientations of fractional interpolation, with factor \((1+.132/X)/(1-2/a)\le1+.239/X\); the extremal ratios are \(.999\cdot4/5-.239=.5602\) and \(1-(1+.239/4)/5=.78805\), respectively.

For the auxiliary submersion in both ambient sizes again allow \(t\le a\); test up to \(e\le.92a\). Since \(b\ge4000,\ R>.9694N,\ R-e+1>.9692N\), the minimum rank \(K>.959a\): the rank-variety dimension for \(k'\le.959a\) is at most \((1-.041(1-.959/4))N<.969N\). Thus \(2K(R-e+1)>1.858aN>1.84aN\) and both tests hold. The mixed-test coefficient bound is \(d-H+m+j\ge.9375Y(L-m)\).

For \(m\ge.27a\) choose
\[
          x=\lceil.52m/X\rceil,\quad y=\lceil2QX\rceil,\quad
          e=\lfloor\min(m,.92a)\rfloor .
\]
The integer \(n_1>.56m/X\) implies \(x\le n_1\), and \(y\le.201a<.788m\). We have \(x+y<.879m\) and \(x+y\le.852a\), using \(.52 L/X\le.65a\). Moreover \(xy\ge1.04Qm>H\), so \(xy-H+m+j\ge e\). Therefore (M) forces \(.9375eY\le x+y\). If \(e=m\) this contradicts \(x+y<.879m\); otherwise \(.9375e\ge.9375(.92a-1)>.852a\).

For \(m<.27a\), take \(M=1\) at \(m=1\), otherwise \(M=\max(2,\lceil m/16\rceil)\). Put \(t=\lceil(H+.67a)/M\rceil,\ e=tM-H\). For \(m>1,\ H/M\le16(1.033)Q\le.414a,\ M\le.018a\), so \(t+M<.77a\); for \(m=1,\ t+M<.70a\) directly. Thus \(t+M\le a\) and \(e<.688a\). With \(H/E\le1.033(.27)/4<.07\), the ordinary plane test gives \(.67(.5-.07)aE<1.033(.27)aE\), impossible. Use the same integer interpolation to finish.

## Corollary for arbitrary third axis

Suppose \(X\ge4,\ a\ge\max(650X,48X^2)\). If \(E<2L\), then \(c>N/2-L>50X^2a\) and the existing LINEAR_50 theorem applies. For \(E\ge2L\) and \(ac\ge10b^2\) use the theorem above. In the remaining range, \(L+c<10.313X^2a\), hence \(Q>V=a/(10.32X)\) (subtracting \(1/L\) for floor, as in the 9/2 theorem). The canonical index is at least \(\lfloor Q\rfloor>V-1\), since \(Q<a/2\). As \(V\ge650/10.32>62.9\),
\[
 (t-22)t(t-1)>(V-23)(V-1)(V-2)>.60V^3>
 1.25Xa\ge L
\]
(the penultimate comparison uses \(.60\cdot48^2 > 1.25\cdot10.32^3\)). This is within the proved budget of WIDE_FREE, and \(t\ge62\). The equality and G27 positive results therefore cover all remaining c exactly as in the 9/2 corollary.
