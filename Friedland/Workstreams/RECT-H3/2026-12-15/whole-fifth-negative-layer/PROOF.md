# Rectangular H3 throughout the fifth negative layer

**M+C.** Let \(4\le a\le b<c<(a-1)(b-1)\), \(L=a+b-2\), \(r=\lceil abc/(L+c)\rceil\), \(E=ab-r\). If \(E=2L+5\), the actual \(r\)-point tangent sum has full rank for every such triple, with the prescribed integer-grid witness.

At \(a=4\), \(r=2b-9<2c\), contrary to \((r-2c)L\ge5c>0\). At \(a\ge6,L\ge25\), the [weighted projected packet theorem](WEIGHTED_PROJECTED_Y5.md) treats all critical \(c\), without a remainder or width test. Its new ingredient is the [exact bilinear span of a rectangular projected moving component](RECTANGULAR_PROJECTED_SPAN.md), even when the full intersection has additional components.

## Maximal third dimension and exhaustiveness

For fixed \(a,b\) in this layer, \(r=ab-2L-5\) is fixed. Critical third dimensions have
\[
 (r-1)L/(E+1)<c\le rL/E,\qquad b<c<(a-1)(b-1).
\]
If there is an integer here, let \(c_*=\min((a-1)(b-1)-1,\lfloor rL/E\rfloor)\). A full-span witness at \(c_*\) projects to every smaller \(c\) in the same-\(r\) layer: the images of all three original tangent-arm groups are in the corresponding groups of the projected marks. The integer-grid bridge is applied anew there.

At \(a=5\), let \(N=a-2=3\), \(K=r-2c\), \(P=c-K\). Since \(K\ge5r/E\), the identity
\[
             5N/2-5r/E=\frac{5(2N+5)(N+2)}{2E}
\]
gives \(K\ge8\) for \(b>136\). From \(P=(r-3K)/2\) and \(r=Nb-2N-5\) one obtains \(5\lceil P/K\rceil<b-2-5/N-5/2<b-5\). The strict lower ceiling bound and \(r(L-18)>7L\) give \(P>2K\); both fixed-mark area inequalities follow from \(5\lceil P/K\rceil<b\). The ordinary fiber–Hartogs theorem applies. In addition, any overflow at \(a=5\) would force \(K\le7\) from \(2\sigma=(2K-5N)b+(K+5)(2N+5)<8K\), hence \(b\le132\).

Below the stated tails, the enumerator uses the archived \(c=L\) boundary and the ordinary allocation with exact gates \(P\ge2K\), \(k_*=\lceil P/K\rceil\), \((a-3)(b-3)\ge2k_*+3,\ (a-2)(b-5)\ge2k_*\), \(5k_*\le L-5\). In that ordinary allocation, three span rules suffice: the archived fiber–Hartogs criterion if additionally \(5k_*\le b-5\); the projected principal-component proof with \(b\ge20,\ 5k_*\le b-1\) (at a generic a5 predecessor divisor the only low-codimension dependence supports use at most three families, with at most fourteen projective coefficients against \(b-4\) constraints); and successive mobile Bertini when \(a\ge8,L\ge20\) (singleton next-family cap \(b+4-t_0\), double \(15-t_0\), three-plus finite, and Hall for two extra gradients). All facts here are for the ordinary internal-cycle systems. No short-\(L\) overflow proof is used. At \(a\ge6,L<25\), necessarily \(a\le13,b\le20\); at \(a=5\) it remains enough to inspect \(b\le136\). The exact program implements a superbox and returns precisely 60 maximal-third exceptions.

## Exact ranks and interpolation

All 60 cases pass GF(1009) replay, using actual product radials, actual pair owner arms and ordered predecessor crosses, and each triple source's one common bilinear extension. The regular and source ranks are checked. The combined dimension-five receiver test has rank \(E-5=2L\), so the owner sectors' rank bound \(2L-2\) forces both incoming cross classes to be independent after projection to the target. Since the predecessor is a cycle, this also gives both literal outgoing cross classes independent in the genuine source quotient and establishes the required true pair-kernel dimensions. Each spill must satisfy the true left-kernel equations of the common-extension/regular matrix; their exact joint rank kills every spill variable. No abstract normal replacement is used.

The blocked echelon computation is exact in the finite field. Its GEMM operations sum ordinary integer products below \(2^{42}\), far below exact binary64 integer-representation bounds. Division by 1009 and floor cannot cross an integer for a nonmultiple at those magnitudes; exact multiples give exact quotient. Results are reduced to GF(1009). The small independent comparison uses direct integer modular elimination.

The literal first derivative proves a nonzero original integer-polynomial tangent minor over the finite field and hence over \(\mathbb C\). Analytic gates use the same real tangent deformation in characteristic zero. A full minor has total degree at most \(2abc\); the iterative univariate root bound gives a nonzero value on the prescribed finite grid. This proves the entire fifth layer, not unrestricted H3.
