# Independent arithmetic audit of the odd partial-rank theorem

2026-12-07. This note audits the arithmetic, dimensions and hypotheses in
ODD_PARTIAL_RANK.md. The geometric construction is being reviewed separately.
No random scan, new geometric assertion, Lean verification or official
acceptance is claimed here.

## 1. Parameter domain and dimension identity

The stated hypotheses are sufficient for the parameter counts:

\[
t,h,q,k\in\mathbb Z,\qquad t\ge1,\quad 1\le h\le t,\quad
q\ge1,\quad k\ge0.
\]

Put \(e=t-h\), \(a=2t+3\), \(m=h+2q\), \(r_0=aq\), and
\(D=a+2m-2=2t+2h+4q+1\).
The first-factor dimensions total \(3+2t=a\), and each long-factor
dimension totals \(h+2q=m\). Each head block contains \(3+2t=a\)
pure points, giving exactly \(r_0=aq\).

A nonzero pure tangent has dimension \(D\); a marked first arm has
dimension \(a\). Regardless of overlap, the partial conormal therefore
has dimension at least

\[
\begin{aligned}
[am^2-r_0D-ak]_+
 &=a[(h+2q)^2-q(2t+2h+4q+1)-k]_+\\
 &=a[h^2-(2(t-h)+1)q-k]_+ .
\end{aligned}
\]

Thus the reverse dimension bound in Section 6 is exact and has the
correct positive part. If the geometric upper bounds there hold, their
sum is \(3[A]_++2t[A]_+=a[A]_+\), proving equality, where
\(A=h^2-(2e+1)q-k\). No assumption \(A\ge0\), \(k\le h^2\), or
distinctness of the marks is needed for this count. Generic marks
saturate the core when their number is large; extra marks can remain.

The internal-seed estimate in Section 2 is also correct. For \(v\) points
in an \(a'\)-by-\(b'\)-by-\(c'\) product subspace, splitting the ambient
tangent arms by the three exterior factors gives the upper bound
\(a'b'c'+v((a-a')+(b-b')+(c-c'))\). Subtracting this from \(vD\)
gives the asserted loss. In the \(3\)-by-\(2\)-by-\(2\), three-point
case the loss is \(15-12=3\). Summing the individual block rank bounds
gives at least \(3q\) loss for zero-tail blocks, even if their tangent
sums intersect further.

## 2. Expected rank and the signed budget identity

At the expected point count

\[
r_{\rm crit}=\left\lceil\frac{am^2}{D}\right\rceil,\qquad
\sigma=r_{\rm crit}D-am^2,\qquad 0\le\sigma<D,
\]

one must impose \(k=r_{\rm crit}-aq\ge0\), as the source does. This
condition is not automatic for arbitrary allowed \(h,t,q\). For example
\(t=h=1,q=10\) gives \(a=5,m=21,D=45\) and
\(r_{\rm crit}=49<aq=50\). In general, the exact criterion is

\[
k\ge0
\iff am^2>(aq-1)D
\iff a\bigl(h^2-(2e+1)q\bigr)>-D.
\]

For \(k\ge0\), direct substitution gives

\[
\begin{aligned}
aA
 &=am^2-aqD-ak\\
 &=(r_{\rm crit}D-\sigma)-(r_{\rm crit}-k)D-ak\\
 &=k(D-a)-\sigma=2k(m-1)-\sigma.
\end{aligned}
\]

This identity is signed. The actual partial corank still to be killed is

\[
\delta_{\rm partial}
 =a[A]_+=[\,2k(m-1)-\sigma\,]_+.
\]

The source uses \(A\) correctly in its displayed identity. A useful
presentation clarification is to keep this positive-part distinction
explicit in any later remaining-map statement.

Once the first arm of a marked point is included, its two long arms add
at most \(2(m-1)\) dimensions: each \(m\)-dimensional long arm contains
the common radial line, which is already in the first arm. Their
intersection modulo that first arm is zero for nonzero factors before
any further quotient; quotienting by the other tangent directions can
only lower their contribution. Thus the maximum omitted capacity is
indeed \(2k(m-1)\), but the identity supplies no independence or
surjectivity of those omitted arms. If \(A>0\), their required rank is
\(2k(m-1)-\sigma\); if \(A\le0\), the partial span is already full.

In particular, sufficient full rank without using omitted arms requires
\(2k(m-1)\le\sigma<D\). This is a restrictive numerical condition,
not a general conclusion at the critical count.

The partial theorem itself does not require the ordered square-format
condition \(a\le m\). To apply it to that ordered parent one must also
check \(h+2q\ge2t+3\). Both explicit families below satisfy this condition.

## 3. The two infinite corollaries

For \(t=h\ge2,q=h^2,k=0\), one has \(A=0\),

\[
m=h(2h+1),\qquad D=(2h+1)^2,\qquad
am^2=ah^2D.
\]

Therefore \(r_{\rm crit}=ah^2=r_0\) exactly and \(\sigma=0\).
Moreover \(m-a=2h^2-h-3\ge3\) for \(h\ge2\). The claimed perfect
count and ordered format are correct.

For \(t=h\ge2,q=h^2-1,k=1\), again \(A=0\), and

\[
m=2h^2+h-2,\qquad D=4h^2+4h-3,\qquad r=aq+1.
\]

The slack is

\[
rD-am^2=2(m-1)=4h^2+2h-6,\qquad
D-2(m-1)=a>0.
\]

It follows that \(0<\sigma<D\), so the stated \(r\) is exactly
\(r_{\rm crit}\), not merely a sufficient larger count. Also
\(m-a=2h^2-h-5\ge1\) for \(h\ge2\).

Thus both infinite corollaries follow arithmetically from the partial
geometric theorem. The usual parameter-dimension lower bound supplies
the matching expected generic-rank lower bound. This audit makes no
new-to-literature claim.

## 4. Status

No arithmetic contradiction or missing sign hypothesis was found.
The source already states the essential \(h\le t\), \(q\ge1\) and
critical-count \(k\ge0\) hypotheses. The only recommended clarification
is to distinguish the signed budget \(aA\) from the nonnegative partial
corank \(a[A]_+\), and to check \(a\le m\) when asserting membership in
the ordered assigned parent. Exactness remains conditional on the
separately audited geometric upper bound in Sections 3–6.
