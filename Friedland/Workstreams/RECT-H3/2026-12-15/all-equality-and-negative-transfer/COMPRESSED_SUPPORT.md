# Compressed projections: sharpened all-rank box

This extends [the prior uniform support cutoff](../uniform-high-rank-support-cutoff/PROOF.md) with the same notation, first-dimension estimate and bounded-pencil gap (3). A stronger claim is
\[
                         b<3p^2 \qquad (p\ge5).
\]
The earlier bound \(b<10p^2\) is independently valid; this refinement is not a complete solution.

## Smaller incidences

The following strengthen both projected incidence counts (1) and (2) there:
\[
 tr\le pc+D_z,\quad D_z=t(ap-v)-p^2,\qquad
 tr\le vb+v(at-v)-pt.                                      \tag{4}
\]
Indeed choose a general ordered list of \(t\) linear combinations of the \(v\) rows of \(A\) to form \(B\), a linear \(t\times p\) pencil. Its evaluations have rank \(t\) at all marked \(x_i\), simultaneously since these are finitely many open conditions with each separately attainable. The incidence \(B(x_i)Nz_i=0\) costs \(tr\) conditions over generic \((x_i,z_i)\), with \(atp+pc\) parameters for \(B,N\). The fiber contains \(tv\) dimensions from the row choices, since the \(v\) rows as linear-form vectors are independent by no common left kernel. It contains \(p^2\) further dimensions from changes of the \(p\) coordinates, independent because \(N\) is onto. In detail, \((U,g)\mapsto(U A g^{-1},gN)\) is injective on the open row choices times \(\mathrm{GL}_p\). This proves the first inequality. Transpose for the second.

If some \((t+1)\)-minor is not identically zero, take instead an ordered list of \(t+1\) row combinations preserving both the nonidentically zero minor property and rank \(t\) at every mark, again a nonempty open. Forget \(N\). As in the original count, use \(a\) free basis points, the \(a\) matrix values of size \((t+1)\times p\) and rank \(t\) there, and the at least one condition on each other marked \(x_i\). The fiber dimension is at least \((t+1)v\) from the row choices. Thus
\[
 r\le a+at(p+1)-(t+1)v=a+at(p-t)+(t+1)(p+\Delta).           \tag{5}
\]

## Quadratic cutoff

If \(\Delta<2(a-3)\), then (3) forces (5). From \(r\ge ab/2-a(a-2)/4\), \(t\le p-1\), \(a\le3p+2\), one gets
\[
 b\le a/2+1+2t(p-t)+2(t+1)(p+\Delta)/a
 <p^2+11p/2+2<3p^2
\]
using \(2t(p-t)\le p^2/2,\ 2p^2/a\le p^2/2\).

Suppose henceforth \(\Delta\ge2(a-3)\) and \(b\ge3p^2\). We first sharpen to \(a<2p\). Indeed \(a/b\le(3p+2)/(3p^2)\le1/4\). In the endpoint argument for \(p>2r^2/[S(r+c)]\), \(S\le5b/4\), and the endpoint \(c=b\) gives a lower bound \(32a^2/[45(a+9/4)]\) on the latter expression, using \(L+b\le9b/4\). The other endpoint \(c=ab-S\) gives \(4(a-2)/5\). Both exceed \(a/2\) for \(a\ge6\); \(a\le5\) is immediate.

Put \(E=ab-r\le rL/c\). From the second inequality in (4),
\[
 (at-v)(b-v)\le tE-pt\le p(L-t)+D_z L/c,
\]
using the first inequality in (4) for the last step. Substituting \(at-v=p+\Delta\) yields
\[
 \Delta b\le\Delta v+pv+p(a-2-t)+D_z L/c .
\]
Here \(pv+\max(D_z,0)\le ap^2\): if \(D_z\le0\), use \(v\le at\); otherwise \(pv+D_z=atp+(p-t)v-p^2\le at(2p-t)\le ap^2\). Moreover \(L/c\le1+(a-2)/b\), and \(\max(D_z,0)(a-2)/b\le a(a-2)/3\). Hence
\[
 b\le v+\frac{a}{2(a-3)}(p^2+p+a/3).
\]
If \(a\ge6\), the coefficient is at most one, and \(v\le at-p\le (2p-1)(p-1)-p\). Thus \(b<3p^2\). For \(a=5\), use \(v\le4p-5\) and coefficient \(5/4\), again giving \(b<3p^2\). For \(a=4\), \(v\le3p-4\) and coefficient 2 give \(b\le2p^2+5p-4/3<3p^2\). All cases contradict the supposition.

## Optional stronger gap for bounded pencils

In (3), the intersections with a fixed general slice \(C\) span its whole column space: the spaces \(C\ker B\) over general \(B\) lie in those intersections and span \(\operatorname{im} C\) since the common row intersection is zero. Thus the overlap when there are \(s\) previous general slices is at least \(t-u+\min(u,s-1)\), by generic growth until saturation. Transposing and summing gives
\[
 \Delta\ge(a-2)(t-u-u')+\sum_{j=1}^{a-3}(\min(u,j)+\min(u',j))
 \ge(a-3)+\sum_{j=1}^{a-3}\min(t-1,j).
\]
For the last inequality, increasing \(u,u'\) until they sum to \(t\) can only reduce the first bound, and the concave sum is minimized at an endpoint \(u=1\) or \(u'=1\). In particular \(\Delta\ge a(a-3)/2\) when \(t\ge a-2\).
