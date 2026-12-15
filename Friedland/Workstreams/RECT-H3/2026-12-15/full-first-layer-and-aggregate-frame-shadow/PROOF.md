# A whole deficit layer and an all-aspect bounded-deficit corridor

Use \(L=a+b-2,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r,\ d=E-L\).
The strict rectangular H3 inequalities and the previous positive/equality
results are assumed as in the common proof trace.

## Effective whole-layer theorem (M)

For every \(a\ge10^6,\ a^2/120\le b\le9a^2/20\), all allowed \(c\)
with \(E<2L\) have full ordinary critical tangent rank. The point is
that \(E-L\) may be as small as one; no lower bound on \(d/L\) remains.

- \(d=0\), \(L-2\), \(L-1\) are the earlier equality/positive layers.
  For \(d=0\) each \(K_i=0\) is also immediate.
- \(1\le d<200\) follows from the [low-deficit junction](LOW_JUNCTION.md).
- \(d\ge200,\ D=d/L\le1/50\) follows from [the aggregate frame shadow](AGGREGATE_SHADOW.md).
- \(D>1/50\) implies \(D\ge20/\sqrt a\) by \(a\ge10^6\).
  Apply the already published [vanishing-ratio strip](../first-layer-half-square-and-cut-lattices/VANISHING_RATIO_STRIP.md) for \(d\le L-3\).
There are no cases with \(d<0\) in strict H3: \(c\le ab-L\) implies
\(abL/(L+c)\ge L\).

## Asymptotic theorem (M), with no deficit-ratio hypothesis

Fix \(0<\epsilon\le2/5\), \(\eta=1/50\), \(J=\lceil4/(\epsilon\eta)\rceil\),
\(T=\lceil4J/\eta\rceil\). Then for
\[
 a\ge 10^5T^2,\quad 4a\le b\le(1/2-\epsilon)a^2,\qquad E<2L ,
\]
every strict H3 format has full critical tangent rank. The threshold is
coarse but explicit; it depends only on the desired margin from \(a^2/2\),
not on \(c\), the defect ranks, the slack, or \(d\).

For \(b\le a^2/120\) use [the earlier small-deficit theorem](../local-cuts-and-symmetric-long-axis/QUADRATIC_TAIL.md),
which only needs \(25(E/L)b\le a^2\) in the strict layer. For
\(b\ge a^2/120\), the boundary cases and \(d<200\) are as in the
effective theorem: the junction only uses the lower bound on \(b\), and
also follows from the independent corridor below. When \(d\ge200\)
and \(D\le1/50\), the aggregate proof permits **all** \(b\le a^2/2\).
When \(D\ge1/50\), apply [the earlier asymptotic strip](../first-layer-half-square-and-cut-lattices/ASYMPTOTIC_STRIP.md)
at \(\eta=1/50\). The only theorem with a positive lower bound on \(D\)
is used in this last branch, not imposed on the final conclusion.

## Independent corridor (M)

For any \(4\le a,\ b\ge4a,\ 1\le d\le a-2,\ d^3\le 4b\),
the strict H3 ordinary tangent map is onto. This corridor imposes no
upper bound at all on \(b\). Write \(E=kd+e,\ 0\le e<d\).
If \(e=0\) use the indicator rows of the low-deficit junction and the
all-width full normal-sum theorem. If \(d=2,\ e=1\), its disjoint-line
proof applies: \(k+2\le b\) since \(b\ge a+3\), and
\(r\ge2k+2\) follows from \(r=ab-a-b\), \(2k+2=a+b+1\).
The only remaining cases have \(d\ge3\).
Then \(E\le b+2a-4\), \(k\ge\lfloor d^2/4\rfloor\) by \(d^3\le4b\),
and in fact \(k\ge3\) since \(b\ge4a\) and \(d\le a-2\).
If \(e=1\), the remainder-one receiver theorem applies provided
\(k+1+k\lceil(d-1)/k\rceil\le b\).
Here \(k\ge d-1\) (use \(\lfloor d^2/4\rfloor\ge d-1\)),
so this is \(2k+1\le b\): indeed \(2k+1\le 2E/3+1\le b\).
If \(e\ge2\), the multiple-receiver theorem applies:
\(e\le\min(a-3,b-d-1)\), and for \(j=(d-e)\bmod e\),
\[
 ej\le e(d-e)\le\lfloor d^2/4\rfloor\le k,\qquad
 1+\lceil d/e\rceil k\le1+(2/3)E\le b .
\]
Its other assumptions hold: \(d\le b-2\), and
\(rd\le(r-c)E\) by \(rL-cE\ge0\).
This proves injectivity on the actual pair normals and hence the true
tangent conclusion by the explanations in the junction.

In all three theorems a nonzero maximal minor has total degree at most
\(2abc\), so coordinatewise interpolation yields an integer witness in
\(\{0,\ldots,2abc\}\). These arguments do not resolve the higher negative
layers, all of the extreme aspect ratios, or unrestricted H3. They
do not assume or assert official verification.
