# Full strict short-third H3 for every a≥63

**M+C (finite integer arithmetic only in the extension from 63 to
1017).** The theorem for \(a\ge1018\) is the fixed-active mixed
Hessian literal descent and its \(b\ge17a\) independent seed
theorem, plus the canonical positive band below. No new finite
tangent-rank replays are used here. It does not address the
long-third branch, and a bounded short-third complement \(a<63\)
still needs separate work.

## 1. Every b≤17a for a≥63 uses previously proved ranks

Let \(X=b/a\in[1,17]\), \(L=a+b-2\), \(c<L\).
Then \(ab/(L+c)>aX/[2(1+X)]\). Thus
\(E=\lfloor abL/(L+c)\rfloor\ge L\lfloor aX/[2(1+X)]\rfloor\).
Writing \(s\) for the canonical maximal index with \(f(s)\le E\),
we have \(s\ge\lfloor aX/[2(1+X)]\rfloor\);
also \(E\le f(a-1)\) since \(R\ge b\).
The strict negative subinterval \(E>sL\), if \(s<a-1\),
requires \(L>s(s+1)\), since
\(f(s+1)=(s+1)(L-s)\).
If \(X\le11\), eliminate this inequality directly.
For \(z=aX/[2(1+X)]\), \(s(s+1)\ge z(z-1)\ge (1+X)a>L\)
when \(a\ge4(1+X)^3/X^2+2(1+X)/X\).
The first function peaks at an endpoint on [1,11]
(derivative changes sign from − to + at 2), and at X=11 it
is \(6912/121<58\), while the second term is ≤4. Thus
equality or the canonical positive theorem applies for \(a\ge63\).

If \(X\ge11\), then \(s\ge30\). Indeed with \(z\) as above,
if \(z<30\) then \((30-z)L\le
a[30+X(30-a/2)]\le a(360-11a/2)\le850.5<870\)
at \(a\ge63\) (the last quadratic is decreasing there).
If \(z\ge30\) there is nothing to bound. Therefore
\(E=\lfloor abL/(L+c)\rfloor\ge f(30)=30L-870\).
Moreover \(s\ge\lfloor11a/24\rfloor\), and
\(2s(s-1)\ge2(11a/24-1)(11a/24-2)>18a\ge L\)
for \(a\ge63\). To check: the difference between the two sides
is a quadratic with positive derivative from \(a=63\), and
substitution at 63 gives a positive difference.
In any strict negative layer, the archival NEGATIVE_BEYOND
theorem now applies: in its notation \(J_p<L\), \(q\ge1\),
\(W=s(s-1)\), so \(J_p-R_{\rm euclid}\le J_p<L<2W\le(q+1)W\).
The other gates \(s\ge30\), \(t=s+1\le a\), and strict layer
are as stated. Equality or positive was already covered.
This proves full literal tangent rank for the entire
\(a\ge63,b\le17a,c<L\) band.

NEGATIVE_BEYOND pinned commit 66453725, blob
16109b86bb5c14508f4590471d35f9013210754a,
Friedland/Workstreams/RECT-H3/2026-12-15/contact-planes-and-global-negative-peeling/NEGATIVE_BEYOND.md.
Canonical equality and positive as in the prior ledger.

## 2. Finite arithmetic bridge for 63≤a<1018, b≥17a

Let \(J>0\) be the actual target critical residue and use
the integer constant-J budget as in the prior seed note.
Take \(b_{\max}\) greatest same-parity width ≤17a, already
known full by §1. If \(J S_{\max}\ge P\), it is already a
full critical member of the same plateau (critical target
ensures \(J-4<P/S_{\max}\)); width propagation within this
plateau follows from G59. Otherwise only the top unsaturated
positive residue must be inspected:
\[
 J_{\rm top}\equiv J\pmod4,\quad
 J_{\rm top}<P/S_{\max},\quad J_{\rm top}-4<P/S_{\min},
 \quad J_{\rm top}\le C_2,\quad J_{\rm top}\le a\delta/2,
\]
where \(S_{\min}\) is the least same-parity width ≥17a.
Every actual target J belongs to this set: \(J-4<P/S_{\rm target}
\le P/S_{\min}\), and the uniform capacity inequality
\(J\le C_2\) follows from \(S\ge35a-1\) and
\(C_2\ge .028836 a^2\); explicitly
\[
 (35a-1)(.028836a^2-3)-a(a-2)^2
   =.00926a^3+3.971164a^2-109a+3>0
\]
for \(a\ge63\). Also \(J<a\delta/18+4\le a\delta/2\).
At a candidate earlier b with x=b+c use chart \(C_2\) if
\(x\ge6a-1\), else \(C_1\) if \(x\ge4.8a+1\), else \(C_0\).
Here \(C_i=(p_i+1)(K_i-p_i)\) and chart parameters are
\[
 (K_0,p_0)=(\lfloor.17a\rfloor+1,\lfloor a/16\rfloor),\quad
 (K_1,p_1)=(\lfloor.345a\rfloor+1,\lfloor a/10\rfloor),\quad
 (K_2,p_2)=(\lfloor3a/8\rfloor+1,\lfloor27a/250\rfloor).
\]
The literal fixed-active mixed Schur proof needs \(2p_i\)
below the old ordinary matrix exclusion and the first
flattening support dimension at least \(K_i\). These follow
from the same exact cost as previously audited, with the
following positive low-x margins. For first flattening:
tier zero \(.0189a^2-a/2+2\) at \(x=2a+1\);
tier one \((1.9-.345\cdot5.455)a^2-a/2+2\) at
\(x=4.8a+1\); tier two \(a^2/64-3a/4+2\) at \(x=6a-1\).
All positive for \(a\ge63\), higher x increases them.
For ordinary matrix slices use respectively \(\gamma=a/8,a/5,
.216a\) instead of a rank bound, with margins respectively
\(a^2/64+5a/8+1\), \(.03a^2+.55a+1\), and
\(.000656a^2+.466a+1\). Floors give \(2p_i\le\lfloor\gamma\rfloor\).
Thus the actual descent is valid from any such chart onward.

A seed is valid if \(J_{\rm top}\le C_{\rm chart}\)
and \(\sigma=RS-abc\le q=R-r_0(J_{\rm top})\).
Convexity deletion from the full critical span in §1 makes this
old tuple independent, and all lower residues use subsets, the
same chart, and the same single-sector bound. Thus one successful
seed suffices for every smaller allowed unsaturated target J.
No all-residue extrapolation from a sample is taking place.

## 3. Exact replay and exceptional plateau bases

The deterministic scan for \(63\le a\le84\) has 3,102 rows,
14,238 checked widths, 6 vacuous rows and the three exceptions
shown below. The scan for \(85\le a\le1017\) has 1,022,568 rows,
1,257,476 width checks, and the four exceptions shown below.
All integer products are far below 2^53. The 32-bit digest
asserts deterministic replay identity only.

For each exceptional family, directly handle **every**
positive residue ≤ its failed top, not just the failed top.
The table gives the first same-parity critical width:
\(J-4<P/S\le J\) at the given entry and \(P/S>J\) at the
preceding same-parity width, all verified by exact products.
At larger widths on a fixed J plateau, G59 gives literal full
rank (the increment is exactly +a as J is fixed). The table's
small widths already meet the original strict admissibility.

| a | δ | J | b | c | canonical s | Y=E−sL | pinned proof |
|---:|---:|---:|---:|---:|---:|---:|---|
|73|1|1|5076|5146|36|0|canonical positive|
|76|2|8|1315|1387|36|2|NEGATIVE_BEYOND: \(q=1,G=1385,W=1260\)|
|76|2|4|2701|2773|37|0|canonical positive|
|77|1|1|5662|5736|38|0|canonical positive|
|101|1|5|1892|1990|49|−1989|canonical positive|
|101|1|1|9850|9948|50|0|canonical positive|
|104|1|4|2539|2640|50|3|NEGATIVE_BEYOND: \(q=1,G=2635,W=2450\)|
|122|1|6|2311|2430|59|−2429|canonical positive|
|122|1|2|7171|7290|60|1|SMALL_Y: \(s=60,\ 1\le Y<20\)|
|160|1|8|2993|3150|77|−3149|canonical positive|
|160|1|4|6143|6300|78|1|NEGATIVE_BEYOND: \(q=1,G=6299,W=6006\)|

SMALL_Y path:
Friedland/Workstreams/RECT-H3/2026-12-15/bounded-gale-closure-and-extended-negative-routing/SMALL_Y.md.
At the a=122 exceptional point, \(L=7291>2(W+Y)=7082\),
thus the direct small-Y cluster theorem applies.
The G59 same-plateau width proof is
short-third-two-width-repair-and-seed-atlas/PROOF.md.
The usual nonzero literal tangent determinant gives an
integer-grid witness. This proves the claimed range, not the
finite small-a residual or the long-axis branch.

Exact executable replay (Node):


Run `node verify_short_63.mjs` for the finite arithmetic replay.
