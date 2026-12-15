# A uniform lower bound on contact size and a lossless band

**M.** Let \(a\ge500,\ b\ge300a,\ 3L/2\le E<2L-2\). For a
hypothetical generic non-contained Gale obstruction (\(p<c\)),
\[
                  m>6a .
\]
Consequently, if also \(b\le(19/10)a^2\), every actual-label cut has zero
loss: \(\tau_v=0\) for \(0\le v\le w-1\). This does not exclude the
obstruction itself.

## Compression to rank \(20a\)

Use the radial coefficient expansion and uniform selected lift independence
in [the previous local compression](../local-cuts-and-symmetric-long-axis/LOCAL_CUT.md)
and the sequential estimate \((*)\) of
[the line-contact proof](../local-cuts-and-symmetric-long-axis/LINE_EXTENDED.md).
Write \(D=(E-L)/L,\ H=E-p,\ M=m+j,\ w=L-M,\ s=p-w\).
Suppose \(m\le6a\). Movement gives \(H\le rm/(c-L)\).
In fact \(H<(1.01+D)m\): put \(Q=1+D=E/L<2\).
The identity \(r=cQ+\sigma/L\), the strict upper bound
\(\sigma<L+c\), and \(c/L=N/(E+\theta)-1>N/(2L)-1>248\)
for some \(0\le\theta<1\) give
\[
 r/(c-L)< Q+\frac{Q+1+c/L}{c-L}< Q+.01.
\]
For the last strict inequality use \(Q<2,\ L\ge150000,\ c/L>248\).
In particular \(H<2.01m\), and
\(s=d-H+M\ge d-H+m>(D-.021)L\), because \(m\le6a\) and \(L\ge300a\).

Select \(a\) labels and choose a total of \(B_0=\min(am,H+20a)\)
tangent directions as equal-sized as possible from the \(m\)-planes
\(J_i\). This uses at most \(b-a\) directions per label: \(m\le6a\le b-a\).
The selected directions are independent modulo the selected radials:
project the second velocities off the span of the selected second factors
and use that the \(a\) first factors form a basis. The second projection
of the chosen plane at label \(i\) is disjoint in the own quotient from
the other \(a-1\) second factors by generic label symmetry, as in
[the same selected lift argument](../local-cuts-and-symmetric-long-axis/LOCAL_CUT.md).
Then the selected second factors are independent and force all first
velocities to vanish as well.

The span of the projected directions in \(S\) has dimension \(H_0\le H\).
Keep a basis and \(\min(B_0-H_0,20a)\) other directions. If
\(\min(am-H,20a)s>Hw\) there is a nonzero tensor relation with
coefficients in the corresponding \(P_i\), by dimension in the
\(H_0p\)-dimensional target (the number of retained directions is
\(H_0+\min(B_0-H_0,20a)\)). Its coefficient space has dimension at most
\(20a\) by scalar nullity. The omitted-radial correction places the
outside coefficients in \(P_i\). At least one is nonzero by lift
independence; take a generic relation so that all outside coefficients
are nonzero by permutation symmetry. The basis and additional indices
can be chosen on fixed generic chart opens for the selected direction
frames, which do not distinguish the outside labels. Thus the outside
coefficients have the uniform ranks needed for \((*)\).

To rule out this outside list, denote its span dimension by \(e\le20a\)
and use the symbols \(f,z,k',R_0\) of \((*)\), with \(R_0=r-a\).
Then \(f\le e-1\), \(z\le a-1\), and \(k'\ge a-2\) from the rank
dimension gate on those generic \(R_0\) pairs. In detail,
\(R_0>ab-2L-a>(a-2.02)b\) and
\((a-3)(b+3)<(a-2.02)b\) since \(b\ge300a\).
The proof of \((*)\) applies with \(M_1=a(a-1)/2-1\)
and \(M_{1,z}=\sum_j(\min(j-1,a-2)-z)_+\ge M_1-az\).
Also \(R_0-a>(a-2.02)b,\ ab-R_0<2.02b,\ b-f-z\ge .93b\).
Consequently its left side divided by \(b\) is at least
\[
 .93 M_{1,z}+(a-2.02)z\ge.93M_1
\]
as \(a\ge500\). Its right side divided by \(b\) is at most
\[
 40.4a+\frac{(20a)^2}{1200}+\frac{(a^2/2)\,20a}{300a}
 =40.4a+\frac{11a^2}{30}.
\]
The lower bound strictly exceeds this upper bound at \(a=500\) and
thereafter (divide by \(a\)). This rules out the outside list and proves
the necessary inequality \(\min(am-H,20a)s\le Hw\).

For \(m\le20\), its left side exceeds
\((a-2.01)m(D-.021)L\), larger than \((1.01+D)mL\ge Hw\).
For \(21\le m\le6a\), the minimum is \(20a\), since
\(21(a-2.01)>20a\). Then
\(20a(D-.021)L>6a(1.01+D)L\ge Hw\) (already strict at \(D=1/2\)).
Both are contradictions, proving \(m>6a\).

## No increase in the full actual-label cut

Apply the strong form of the [polynomial lattice test](POLYNOMIAL_LATTICE.md).
For \(v\le w-1<L\), \(r-v>ab-3L>(a-3.01)b\) and \(K\ge a-2\), so
\((2K-1)(r-v)>2ab\) throughout this range. A positive increment requires
\[
 m+j+(w-v)
 \le (E-k_*)(1/a+1/b)+(r-3)/(a k_*) < 3.02\, b/a .
\]
Indeed dividing the right side by \(X=b/a\) bounds it by
\(2(1+1/300)^2+a/(a-2)\le 2(1+1/300)^2+500/498<3.02\).
If \(b\le1.9a^2\) this contradicts \(m>6a\).
All cuts are thus lossless in this band by \(\tau_0=0\). No conclusion
about the whole non-contained branch follows solely from a lossless cut.
