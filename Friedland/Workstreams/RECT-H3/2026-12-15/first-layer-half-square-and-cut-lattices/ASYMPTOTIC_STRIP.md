# First budget layer up to half the square, asymptotically

**M.** Fix \(0<\epsilon\le2/5\), \(0<\eta\le1/2\), \(J=\lceil4/(\epsilon\eta)\rceil\),
\(T=\lceil4J/\eta\rceil\). In strict H3, suppose \(a\ge10^5T^2\),
\(4a\le b\le(1/2-\epsilon)a^2\) and \(\eta L\le E-L\le L-3\).
Then the actual critical tangent sum is onto and H3 has an integer witness.

Put \(D=(E-L)/L\). For \(b\le a^2/50\), apply
[the prior small-deficit result](../local-cuts-and-symmetric-long-axis/QUADRATIC_TAIL.md)
since \(25(E/L)b\le a^2\). Otherwise \(b\ge a^2/50\ge300a\).
Then \(c/L>ab/(2L)-1>248\), so \(E<c\) and \(p<c\).
Use the notation and movement bounds of [FIRST_LAYER_STRIP](FIRST_LAYER_STRIP.md):
\(C_*=c/(c-L)<1.01\), \(s>Dw/C_*\), \(d-s<C_*D(L-w)\) and
\(H\le(1+C_*D)m<(1+D+.01)m\).

## Lower bound \(m>Ja\)

Apply the compression argument in [CONTACT_SIZE](CONTACT_SIZE.md) with
\(Ja\) replacing \(6a\) and rank cap \(Ta\) replacing \(20a\).
If \(m\le Ja\) then \(s=d-H+m+j>DL-1.01Ja\ge .99DL\) by
\(L\ge a^2/50,\ a\ge10^5T^2,\ T\ge4J/\eta\).
Again select \(a\) labels (at most \(Ja\le b-a\) directions per label).
The scalar compression uses \(\min(am,H+Ta)\) directions.
The outside pair bounds \(K\ge a-2,\ ab-R_0<2.02b,\ R_0-a>(a-2.02)b\)
and \(M_1=a(a-1)/2-1\) are unchanged.
With \(e\le Ta\), \(f\le e-1,\ z\le a-1\), we have \(b-f-z\ge .99b\).
The sequential estimate divided by \(b\) has left side at least
\(.99M_1\), by \(M_{1,z}\ge M_1-az\) and \(.01a>2.02\).
Its right side is at most
\[
 2.02Ta+(50/4)T^2a+25Ta <40T^2a<.99M_1 .
\]
Thus \(\min(am-H,Ta)s\le Hw\). But both entries multiplied by
\(s\) exceed \(Hw\): \((am-H)s>(a-2.01)m(.99\eta)L>2.01mL\),
and \(Ta\,s>.99\eta TaL\ge3.96JaL>2.01mL\).
Hence \(m>Ja\).

## Upper bound from the first projection

Use \(n,f,y=B-f\) of the effective strip. Now
\(x=(E+1)/(ab)\le(1+D)(1+51/a)/a\), because \(L/b\le1+50/a\).
For \(a\ge1000\),
\[
 C_*-1<x/(1-2x)\le(1+D)(1+60/a)/a.
\]
Indeed \((1+60u)(1-4u(1+51u))\ge1+51u\) for \(0\le u=1/a\le.001\).
The same interpolation choice \(t\ge a-5\) gives \(1/t\le(1+6/a)/a\).
In the estimate on \((m-n)/m\) the factor multiplying \(B/L\) is
at most \(1+(2+70/a)/a\): expand
\((1+(1+6/a)/a)(1+(1+60/a)D/a)\) using \(D\le1\).
Therefore
\[
 n\ge \frac{a-1-(2+70/a)b/a}{L}m\ge\frac{\epsilon a}{L}m>7/\eta .
\]
The middle inequality uses \(b/a^2\le 1/2-\epsilon\) and \(\epsilon a\ge36\).
The last uses \(m>Ja,\ \epsilon J\ge4,\ L/a^2\le .5+1/a\).

Conversely \(y\ge m-n\ge5(a-1)\), as \(n\le a-1,\ m>Ja,\ J\ge6\).
Also \((a-1)/(s y)\le .01\): for \(s\ge20\) use \(y\ge5(a-1)\);
otherwise \(w<C_*s/D<21/\eta\), so \(y\ge b-1-21/\eta>.99b\)
by the size threshold. The own-kernel inequality (1) of FIXED_FIRST
gives
\[
 .99n\le(d-s)/y+f/s\le C_*(1.2D+1/D)<.99(4/\eta),
\]
using \(C_*<1.01,\ \eta\le D<1,\ \eta\le1/2\).
This contradiction excludes the defect.

A nonzero full minor of the actual tangent matrix has total degree at
most \(2abc\); interpolation in each coordinate gives factors in
\(\{0,\ldots,2abc\}\). The theorem leaves other budget layers,
\(b/a^2\ge1/2\), and arbitrarily small \(D\) at fixed size threshold
unresolved; it is not unrestricted H3.
