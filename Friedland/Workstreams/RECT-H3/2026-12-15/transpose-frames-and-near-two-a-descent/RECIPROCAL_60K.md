# All-gap quadratic-width short-third H3 for arbitrary positive plateau residues up to a−3

**M (audited baseline argument).** Assume the verified short-third
\(b\le3a\) theorem and the audited multi-shared Möbius descent. Let
\(a\ge10^6\), \(a\le b<c<a+b-2\), and use the actual critical rank \(R\).
If \(J=4R-a(b+c-a+2)\le a-3\), then this format satisfies H3.
In particular every such short-third format with
\[
 b\ge \left\lceil \frac{a(a-2)^2}{2(a-6)}\right\rceil
\]
is proved, for all gaps \(c-b\) and both parities. This improves the
unconditional cubic tail for these \(a\), but does not cover arbitrary
moderate widths or the long-third branch. No finite witness is used.

## 1. General critical plateau and exact deletion

Fix \(s=c-b\in[1,a-3]\), the parity of b, and a positive integer
\(J\le a-3\) in the appropriate residue class. Write
\[
  D=a+s-2,\quad\delta=a-s-2,\quad S=2b+D,\quad P=aD\delta,\quad
  r_0(b)=\frac{a(b+c-a+2)+J}{4}.
\]
The quantity \(r_0(b)\) is integral on the fixed parity and increases
by \(a\) per two-width step. The difference from the real critical rank
is exact:
\[
       abc-r_0(b)S=(P-JS)/4 .
\]
Thus \(r_0(b)\) is critical exactly when \(J-4<P/S\le J\).
For any fixed target with actual critical residue \(J\), it suffices
to find an independent \(r_0(b_*)\)-tuple at some earlier same-parity
width, or a full critical \(r_0\)-tuple at an earlier width on the
same plateau. In the first case the expected conormal deficit drops by
\(J\) per two-width step and the multi-shared theorem gives at least
that exact decrease until zero, because it uses \(g=J\).
The actual conormal dimension is never below the positive part of
the expected deficit, by counting rows. It is therefore zero at
the target. In the second case zero propagates directly.

We use the concavity deletion criterion from the reciprocal seed note:
if a known full critical rank \(R_*=r_0(b_*)+q\) has
slack \(\sigma\le q\), then the old \(r_0(b_*)\) tangent spaces
are independent. To recall the proof, generic dimensions
\(f_u\) of the spans of \(u\) tangent spaces satisfy
\(2f_u\ge f_{u-1}+f_{u+1}\) by the subspace sum formula on
overlapping generic tuples. The integer increments of \(uS-f_u\)
are thus nondecreasing. A positive deficit by \(u=r_0\)
forces total \(R_*S-f_{R_*}\ge q+1\), contrary to \(\sigma\le q\).

There is nothing to prove if the target has \(b\le3a\).
Otherwise let \(b_{\max}\) be the largest same-parity width at
most \(3a\) and \(S_{\max}=2b_{\max}+D\).
If \(P/S_{\max}\le J\), then automatically
\(P/S_{\max}\ge P/S_{\rm target}>J-4\), so the known
full \(b_{\max}\)-format is a critical seed for this very \(J\).
We henceforth need only \(J/P<1/S_{\max}\).

## 2. Large delta: direct deletion at minimal width

Suppose \(\delta\ge70\). Set \(b_*=a\) or \(a+1\) according
to parity and \(S_*=2b_*+D<4a\).
Since \(a\ge10^6\) and \(D=a+s-2\ge a-1\),
\[
 P\ge70a(a-1)>68a^2\ge4S_*^2+JS_*.
\]
Thus \(R_* -r_0(b_*)=\lceil (P-JS_*)/(4S_*)\rceil\ge S_*\).
The width is in the known \(b\le3a\) range and
its critical slack is \(<S_*\), hence independence follows.

## 3. Small delta: reciprocal slope on a progression of step delta

Assume \(1\le\delta\le69\), so \(D=2a-4-\delta\),
\(1.9999a\le D<2a\), and \(S_{\max}>7.9a\)
(using \(b_{\max}\ge3a-1\)). On the positive-denominator
real q-interval
\[
 \frac{11-3/64}{\delta}\le
       \frac{P}{(4q+J)^2}\le
 \frac{11-1/64}{\delta},
\]
put \(X(q)=P/(4q+J)\). We have
\[
    4.5a<X(q)<5a,
\]
since \(X(q)^2=aD\delta \big[P/(4q+J)^2\big]\) and the
endpoint multipliers lie strictly between \(4.5^2\) and \(5^2\).
All q in this interval are positive: \(J/P<1/S_{\max}\)
gives \(JX/P<5/7.9<1\).

The length of the interval is at least
\[
   \frac{\sqrt P\,\sqrt{\delta}}{256\cdot 11^{3/2}}
   >140\delta .
\]
For the first inequality, invert the monotone slope and
use that the derivative in the reciprocal square-root
difference has magnitude at least \(1/(2\cdot11^{3/2})\)
over the width \(2/64\); the other prefactor is
\(\sqrt P\,\sqrt\delta/4\). The strict inequality follows
from \(\sqrt P\,\sqrt\delta=\sqrt{aD}\,\delta>1.4a\delta\)
and \(a\ge10^6\). Therefore it contains at least 65
consecutive integers of an arithmetic progression with
step \(\delta\).

Choose \(S_{\rm ref}\) in the required residue class modulo 4
for \(S=2b+D\). On this sequence put
\[
 F(q)=(X(q)-S_{\rm ref})/4,\qquad
 H(q)=F(q)+11q/\delta .
\]
The derivative of \(F\) is \(-P/(4q+J)^2\). Consequently,
each step of \(H\) on that progression increases by
between \(1/64\) and \(3/64\). The fractional part of
\(11q/\delta\) is fixed on the progression. Along at
least 64 steps, \(H\) crosses one of the correspondingly
shifted integers; use the point at the crossing if exact,
or the last point before the crossing, to obtain
\(\lceil F(q)\rceil-F(q)\le3/64\). Put
\(S_*=S_{\rm ref}+4\lceil F(q)\rceil\) at that integer q.
Thus
\[
     0\le(S_*-X(q))/4\le3/64 .
\]
It has the correct parity and yields \(b_*=(S_*-D)/2\in[a,3a]\);
indeed \(4.5a<S_*\le5a+3/16\), \(1.9999a\le D<2a\).

The slack of \(r_0(b_*)+q\) is
\[
 \sigma=\frac{(4q+J)(S_*-X(q))}{4}\ge0.
\]
It satisfies both required bounds:
\[
 \frac{q}{4q+J}=\frac14(1-JX(q)/P)>
          \frac14(1-5/7.9)>3/64,\qquad
 \sigma\le (3/64)P/X(q)<1.5a<S_* .
\]
For the second use \(P\le138a^2\) and \(X(q)>4.5a\).
Hence \(\sigma\le q\) and \(r_0(b_*)+q\) actually is the
critical rank. Apply exact deletion at the known \(b\le3a\)
format to get the independent seed.

## 4. Consequence and remaining regions

At the target with \(J\le a-3\) the two cases above supply
an exact seed or an already-full earlier critical tuple,
and the multi-shared descent proves full tangent rank.
For arbitrary critical rank in the strict short-third range
\(J\) is positive and \(J<P/S+4\). Thus \(S\ge P/(a-6)\)
is sufficient for \(J\le a-3\); the displayed uniform
quadratic bound on b is sufficient because
\(P=a((a-2)^2-s^2)\le a(a-2)^2\).
The integer-grid conclusion follows from the ordinary
nonzero literal maximal determinant and interpolation.

Dependencies to pin: the proof of \(b\le3a\) is in
Friedland/Workstreams/RECT-H3/2026-12-15/quadratic-aspect-and-primitive-negative-path/SHORT_AXIS_3A.md
(read at 3f1cefd) and its cited earlier all-large-a result.
The multi-shared proof is in the separately audited note
MULTI_SHARED.md in the pinned G61 package.
The earlier seed note proved the same type of reciprocal
argument for residues \(1,2,3,4\); this construction uses the
step-\(\delta\) progression so that all \(J\le a-3\) are allowed.


# Addendum: quadratic-width all-gap result from a≥60,000

**M refinement; the original independently audited a≥10^6 note is
unchanged.** The theorem in
h3-short-axis-all-gap-quadratic-threshold-20261215.md holds with
\(a\ge60{,}000\) in place of \(a\ge10^6\). Its same-parity
plateau reduction, the known critical \(b\le3a\) dependency,
the deletion criterion, and the multi-shared step \(g=J\)
are unchanged. The large-\(\delta\) case \(\delta\ge70\)
only uses \(70a(a-1)>68a^2\), so it holds here too.

In the \(\delta\le69\) case, if there is no already-full
earlier width in the same plateau, retain \(J/P<1/S_{\max}\)
and \(S_{\max}>7.9a\). Here \(D=2a-4-\delta\ge2a-73>
1.998a\). Replace the original slope interval by
\[
 (9-1/9)/\delta\le P/(4q+J)^2\le (9-1/18)/\delta .
\]
Then \(X=P/(4q+J)\) satisfies \(4.2a<X<4.3a\):
its squared normalized endpoints are bounded below by
\(1.998(9-1/9)>4.2^2\) and above by \(2(9-1/18)<4.3^2\).
That interval in q has length at least
\[
 \frac{\sqrt P\sqrt\delta}{144\cdot9^{3/2}}>21\delta ,
\]
because the reciprocal-square-root derivative is at least
\(1/(2\cdot9^{3/2})\), the normalized width is \(1/18\),
and \(\sqrt{aD}>1.4a\). Hence it contains at least 21
consecutive members of an integer progression of step
\(\delta\); all have q>0 since \(JX/P<4.3/7.9<1\).
For \(F(q)=(X-S_{\rm ref})/4\), the sequence
\(F(q)+9q/\delta\) increases by between \(1/18\) and \(1/9\)
each step. Eighteen steps cross an integer plus the fixed
fractional shift of \(9q/\delta\), so we can select a q
with \(0\le\lceil F(q)\rceil-F(q)\le1/9\).
The selected \(S_*=S_{\rm ref}+4\lceil F(q)\rceil\) has
correct parity, \(4.2a<S_*\le4.3a+4/9\), and
\(b_*=(S_*-D)/2\in[a,3a]\).

Finally
\[
 \frac{q}{4q+J}=\frac14(1-JX/P)>\frac14(1-4.3/7.9)
      =9/79>1/9,\qquad
 \sigma\le \frac{P}{9X}< \frac{138a^2}{9(4.2a)}
      <3.66a<S_* .
\]
Together with \(S_*\ge X\), this proves \(0\le\sigma\le q\)
and \(R_*=r_0+q\) is actually critical. Thus the same
deletion and exact propagation prove the asserted refinement.
No finite rank check or new external dependency is used.
