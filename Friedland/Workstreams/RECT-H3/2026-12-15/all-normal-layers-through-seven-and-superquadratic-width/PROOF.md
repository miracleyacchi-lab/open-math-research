# Full closure of the small normal-dimension layers

**M+C.** In all strict rectangular H3 formats having \(0\le d=E-L\le7\),
the actual ordinary tangent map at the critical value \(r\) is onto
and gives the official integer-grid witness. No extra assumption on
\(a,b,c\), parity, aspect, or Gale support is made. This is the small
**normal-dimension** range, not all of the first negative budget layer.

Throughout let \(L=a+b-2,\ N=ab,\ r=\lceil Nc/(L+c)\rceil,\ E=N-r\).
In particular \(E=\lfloor NL/(L+c)\rfloor\). The exact Gale budget is
\(rd\le(r-c)E\). The a=4 case uses the pinned all-rank four-row proof.
If \(d=0\) the individual normal spaces \(K_i\) are zero. For \(d=1\)
the existing full-spark normal-line theorem and indicator grouping
suffice: each row can take \(E\) normals and the budget gives enough
rows. The complete dimension-two proof is in [D2](D2.md).
For \(d=3\), use [the freed graph coordinate](FREE_COORDINATE.md)
with the \(b\ge11\) general proof and the independent literal finite
replay for \(5\le a\le b\le10\).

## General part for \(4\le d\le7\)

For \(a\ge30\), all \(b\ge a\) are covered purely mathematically.
Write \(E=md+s,\ 0\le s<d\). Then \(d\le b-2\) and \(m\ge8\).
For \(s=0\) use the full normal sums. For \(s=1\), the remainder-one
criterion \(m+d\le b\) follows from \(E\le2b+d-2,\ b\ge30\).

For \(s=2\) and \(d=4,5,6,7\), the arbitrary-remainder theorem
at the prior pin applies with \(v=d/\gcd(d,2),\,q=2/\gcd(d,2)\).
Indeed \(a\ge s+4\);
\(m-1+v+q\le (2b+d-2)/d-1+d+2\le b\)
for the stated \(b,d\). Also \(vm+q=E/\gcd(d,2)\le E\) and
\[
 r-E=ab-2(a+b-2+d)\ge 770>\binom{14}{2}-1.
\]
These prove its disjointness-size gate. (The bound 770 is the
worst \(a=b=30,\ d=7\) using the monotonic formula; a looser
positive value would suffice.)

For \(s\ge3\) use the bilinear nonannihilation theorem. In its
notation \(k=m,\ u=\min(a-3,b-d-1)\ge2\), so its quantity
\(B=m\). Put \(h'=(d-s)\bmod s\). Then \(mu\ge s\) and
\(m\ge e+h'-1\) with \(e=s\), since \(e+h'\le d\).
The capacity is \(1+m\lceil d/s\rceil\le b\).
Indeed for \(d=4,s=3\), \(2m+1=(a+b+1)/2\le b\) by odd
parity of \(a+b\); for \(d=5,6\) use \(\lceil d/s\rceil=2\)
and \(1+2(2b+d-2)/d\le b\); for \(d=7\) use
\(1+3(2b+5)/7\le b\). This checks all the hypotheses.

For \(5\le a<30\) and \(b\ge\max(4a,d^2)\) apply
[the square-root deficit theorem](SQRT_BAND.md).
It remains only \(5\le a<30,\ a\le b<\max(4a,d^2)\).
The replay may still discard a format in this bounded box
if one of the *same proven* normal-sum, receiver-dominance,
remainder-one, arbitrary-remainder, or bilinear conditions holds.
The code applies those gates only for \(d\le b-2\).
No unproved converse is used.

## Exact finite remainder and why it is an actual witness

The exact critical values for fixed \((a,b,d)\) are the consecutive
integers in
\[
 \frac{NL}{E+1}-L<c\le\frac{NL}{E}-L
\]
intersected with \(b<c<(a-1)(b-1)\).
For \(d=4,5,6\) check every remaining such \(c\) in the box
individually. For \(d=7\) it suffices to use the largest such \(c\)
for each remaining pair \((a,b)\). Indeed the value \(r=N-E\) is fixed
throughout that interval; projecting each actual third factor and
the whole ambient third axis preserves surjectivity of the tangent
sum at all smaller \(c\) there. Use the first \(c\) coordinates for
this projection. Thus the same integer factors give a witness.

The replay contains the seed for each explicit array of actual
integer factors. It calculates over \(\mathbb F_{1009}\):
1. \(W\), the annihilator of the \(r\) actual pair radials
   (and checks its dimension \(E\));
2. each \(K_i\subset W\) by annihilation of both actual pair arms
   (and checks its dimension \(d\));
3. the \(r-c\) rows of relations of the actual third-factor
   columns; and
4. the full column rank \(rd\) of the associated Gale map,
   using coordinates of \(W\), not the ambient matrix space.

This is a literal rank computation: a trilinear tangent
annihilator at these actual factors is exactly a linear map
from the third factor into \(W\) whose evaluations satisfy those
Gale equations and belong to the individual \(K_i\).
Injectivity rules it out in the finite field. Full rank of the
original integer tangent matrix then holds over characteristic
zero since a maximal minor is nonzero modulo 1009. Coefficients
in these finite witnesses are integers from 0 through 7.
For the general arguments the existing nonzero-minor interpolation
supplies the integer factors, with degree bound \(2abc\).
No statistical inference from the finite replay is used.

Exact replay totals: 4 format witnesses for d=2, 57 for d=3,
2 for d=4, 27 for d=5, 91 for d=6, and 106 largest-third-axis
witnesses for d=7 covering 388 formats by projection. These 287
integer seed witnesses cover 569 bounded formats including projections;
the rest follow by the general proof.
