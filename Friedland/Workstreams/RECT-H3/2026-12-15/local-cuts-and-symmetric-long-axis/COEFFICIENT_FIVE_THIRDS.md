# Coefficient 5/3 by splitting the aspect estimates

Let \(X=b/a\). In strict H3 the actual tangent map is onto if
\[
 a\ge1000,\qquad X\ge100,\qquad 3ac\ge5b^2,\qquad E\ge2L.
\]
There is no hypothesis on any obstruction rank or on the exact ceiling slack. We use the symmetric-annihilator argument of SYMMETRIC_SUBMERSION, the original sequential incidence of LONG_RADIAL, and the two tests of CONTACT_PLANES/MIXED_HESSIAN. We verify a different allowable rank range for each aspect band. This is a sufficient theorem, not the unrestricted target.

Use \(N=ab,\ Q=E/L,\ Y=Q-1,\ A=a-1,\ B=b-1\), and the defect notation of SYMMETRIC_SUBMERSION. The elementary gates are
\[
 L/c\le .606/X,\quad Q\le .6a/X,\quad a\ge(10/3)X,\quad
 H\le(1+.611/X)Qm,\quad d-H+m+j\ge(1-1.212/X)Y(L-m).
\]
The upper bound for \(H\) uses \(r=cQ+\sigma/L\), \(H\le rm/(c-L)\), \(\sigma/(cE)<.00051/X\), and
\((1+.611/X)(1-.606/X)\ge1+.00129/X\) for \(X\ge100\).
The lower bound is the exact loss estimate (5) of MIXED_HESSIAN. As before \(m\ge1\), \(m<L\), and \(D=H\) since \(c>2L\).

## Generic old differential

At a generic witness of either contact incidence, any failure of the old differential yields the nonzero symmetric annihilator of SYMMETRIC_SUBMERSION, of image dimension \(e'\le e\). Keep its sequential bound, denoting by \(\zeta\) its extra row space and writing \(q_*=f+\zeta\). Set \(a',b'\) to the old axis sizes; \(a'\ge.999a,\ b'\ge.999b\), and for \(t\le a\) the old count \(R_0\) satisfies \(R_0>.9939N\). The old pairs are generic. For each old form its rank \(k'>.993a\), because rank \(k'\le.993a\) has dimension at most \(.993a(b+.007a)<.9939N\) in either ambient product. Thus
\[
 M_0=\sum_{j=1}^{a'}\min(j-1,k')>.498a^2,\qquad q_*\le e'+a'.
\]
To see the first bound, subtract at most \((.007a)^2/2\) from \(a'(a'-1)/2\). For \(100\le X<230\), take \(e\le10.3a\). The left side of the sequential incidence exceeds \(.498(.999-.226)a^2b\), while the right side is below \((.00612\cdot11.3+10.3^2/400)a^2b\). For \(X\ge230\), use \(R_0>.9973N\) and take \(e\le17.1a\). The respective bounds are \(.498(.999-36.2/230)a^2b\) and \((.00271\cdot18.1+17.1^2/920)a^2b\). In each case the left exceeds the right. The generic old differential is therefore onto for these expanded ranges. No assertion is made for arbitrary nonsymmetric full-spark data.

## Contact projections

For the second pure arm put \(v=E/B\le.6066a/X\). As in SYMMETRIC_SUBMERSION choose \(e_0=\lfloor a/v\rfloor,\ t_0=\lfloor e_0v\rfloor\); \(v>1\) ensures the nonzero admissible choice. The fractional loss is less than \(1/(a-v)<1.007/a\); in the high band it is at most \(.302/X\) using \(X\ge230\) (there \(1/(a-v)<1.003/a\)) and \(a\ge(10/3)X\). In the low band it is at most \(.232/X\) using \(a\ge1000,\ X<230\). Consequently, applying the genuine interpolation inequality (4) in FRACTIONAL_PURE_ARM,
\[
 m-n_1\le(1+\kappa/X)(B/L)m,\qquad
 \kappa=.846\ \ (100\le X<230),\qquad \kappa=.915\ \ (X\ge230).
\]
The factor bounds follow by multiplying \(1+\kappa/X\) by \(1-.232/X\) or \(1-.302/X\), respectively. Since \(A/L\ge.999/(1+X)\), this gives \(n_1>.143m/X\) in the low band and \(n_1>.079m/X\) in the high band. In both bands the transposed interpolation gives \(m-n_2\le(1+.611/X)(A/L)m/(1-2/b)\), thus \(n_2>.989m\).

## Excluding the defect in both size ranges

**Large contacts.** In the low band use \(m\ge4.55a,\ x=\lceil .14m/X\rceil,\ y=\lceil7.2QX\rceil,\ e=\lfloor4.6a\rfloor\). The projection bounds give \(x\le n_1,\ y\le n_2\), and \(x+y\le4.4634a<m\). Also \(xy\ge1.008Qm>H\). Thus \(e\le xy-H+m+j\), and the relaxed test (M) gives \((1-1.212/X)eY\le x+y\), impossible since \(Y\ge1\). In the high band instead use \(m\ge7.78a,\ x=\lceil .079m/X\rceil,\ y=\lceil12.72QX\rceil,\ e=\lfloor7.8a\rfloor\). Now \(x+y<7.714a<m\), \(xy\ge1.00488Qm>H\), and the same contradiction follows. In particular the ceilings fit the actual integer projection dimensions and the rank ranges already established.

**Smaller contacts.** In the low band \(H<.0458E\); for \(m\ge20\) take \(M=\max(20,\lceil m/32\rceil)\) and \(\alpha=10.1\). In the high band \(H<.034E\); for \(m\ge34\) take \(M=\max(34,\lceil m/32\rceil)\) and \(\alpha=16.8\). For the respective \(m\) below these constants use \(M=1,\ \alpha=.55\). In each case put \(t=\lceil(H+\alpha a)/M\rceil,\ e=tM-H\). The numerical gates \(t+M\le a\) and \(e\) in the indicated generic submersion range follow from \(H/M\le32(1+.611/X)Q\) in the larger \(M\) cases, together with \(M\le.144a\) in the low band and \(.245a\) in the high band. In the cases \(M=1\), use \(H\le19(1+.611/X)Q\) or \(33(1+.611/X)Q\), respectively. Also \(\alpha a\le e<\alpha a+M\). The original plane inequality gives
\[
 \alpha a(E-H-L+M)\le H(L-M)\le(1+.611/X)mE.
\]
Since \(E\ge2L\), the left exceeds \(.4542\alpha aE\) in the low band and \(.466\alpha aE\) in the high band. At the large choices of \(\alpha\), the bounds exceed \(1.00611\cdot4.55aE\) and \(1.002657\cdot7.78aE\), respectively. At \(\alpha=.55\) they exceed the bound for \(m<20\) or \(m<34\) by \(a\ge1000\). This finishes the proof, including the grid witness by a nonzero full tangent minor of degree at most \(2abc\).

## Every eligible third dimension at large aspect

If \(X\ge100\) and \(a\ge(5/2)X^2\), every eligible \(c\) satisfies strict H3. If \(E<2L\) then \(c>N/2-L\ge(a/2-1.01)b>50Xb\), so LINEAR_50 applies. If \(E\ge2L\) and \(3ac\ge5b^2\), apply the theorem above. Otherwise \(L+c<1.68X^2 a\). Write \(T_0=a/(1.68X)\); then \(T_0>148\) and the canonical index \(t\ge\lfloor T_0\rfloor\), because \(E\ge\lfloor T_0\rfloor L\). The positive case is already proved. In the strict negative case,
\[
 (t-22)t(t-1)>(T_0-23)(T_0-1)(T_0-2)
   >.82T_0^3
   \ge \frac{.82(5/2)^2}{1.68^3}Xa >1.01Xa\ge L.
\]
For the strict ratio bound, normalize the three factors and compare at \(T_0=148\). Thus the existing WIDE_FREE gate applies to the entire remaining \(c\) interval. This is a large-aspect conclusion, not a proof for unrestricted \(a,b,c\).
