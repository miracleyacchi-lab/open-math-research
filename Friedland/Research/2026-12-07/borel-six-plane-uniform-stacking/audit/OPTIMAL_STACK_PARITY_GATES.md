# Exact parity gates after optimal three-row Schur stacking

2026-12-07 JST. This note is an arbitrary-u integer/algebra proof. Its geometric input is the actual optimal three-row stacking conclusion obtained from the Borel six-plane reduction and its uniform detector certificates. Both the nu=1 and nu=3 finite gadgets have now passed independent exact reconstruction, including all six actual detector families and the full uniform exponential nonvanishing arguments; the Borel reduction has also been independently reviewed. See THREE_ROW_BOREL_INDEPENDENT_AUDIT.md. These are paper/computer-assisted results, not Lean acceptance. No finite parameter scan is used here.

## 1. Inputs and resulting uniform threshold

For odd a>=13, write a=4u+1 or a=4u+3, with u>=3. Use the established actual gamma=3 statement for the corresponding even-width construction:

\[
\dim\operatorname{Conormal}=[Z_e-3q]_+,
\quad m=h_e+2q,\quad r=aq+k_e,
\]

where

| a | h_e | k_e | Z_e |
|---|---:|---:|---|
| 4u+1 | 2u | u+1 | 16u^3-4u^2-7u+1 |
| 4u+3 | 2u+2 | 3u+3 | 16u^3+20u^2+u-3 |

This is nu=1 in the first row and nu=3 in the second. In both cases 4k_e-a*nu=3, and h_e is even.

Also retain the already proved actual gamma=1 family-spanning theorem for the opposite odd-width construction:

| a | h_o | k_o | Z_o | Status of its row theorem |
|---|---:|---:|---|---|
| 4u+1 | 2u+1 | 3u+1 | 16u^3-4u^2-3u | New small five-slice nu=3 certificate, exact family span |
| 4u+3 | 2u+1 | u+1 | 16u^3+20u^2+5u | Inherited nu=1 family span |

Each odd construction has exact generic conormal [Z_o-q_o]_+ and hence full span for q_o>=Z_o.

The exact conclusion from these inputs is

\[
\boxed{\operatorname{Spans}(a,m,m,R_a(m))
\quad\text{for every integer }m\ge M_e(a),}
\]

where both width parities are covered and

\[
\boxed{
M_e(a)=2\left\lceil
\frac{a(a-2)^2-3(a-2)}{12}
\right\rceil.
}
\tag{1}
\]

This is precisely the first even width at which the even expected-rank correction is stable. It is a cubic-onset uniform tail. It is not an assertion that all critical pre-tail seeds are solved, and not necessarily an improvement over every previously known individual format or parity.

## 2. The even-width expected count

Put q_0=ceil(Z_e/3). Optimal stacking gives full span for all q>=q_0. The exact parameter slack is

\[
\sigma_e=(aq+k_e)(a+2(h_e+2q)-2)-a(h_e+2q)^2=3q-Z_e.
\]

It is nonnegative and smaller than the denominator a+2h_e+4q-2. Thus r=aq+k_e is exactly R_a(h_e+2q) at every such q.

In the a=4u+1 case,

\[
h_e+2q_0
=2\left\lceil\frac{16u^3-4u^2-4u+1}{3}\right\rceil
=M_e(a).
\]

In the a=4u+3 case,

\[
h_e+2q_0
=2\left\lceil\frac{16u^3+20u^2+4u}{3}\right\rceil
=M_e(a).
\]

These follow by expanding a(a-2)^2-3(a-2), and show that every even width from (1) is covered without gaps or extra congruence conditions.

## 3. The width-one theorem used for the intervening odd widths

For odd a=2s+1, put v=floor(s/2). The actual width-one theorem is

\[
r\ge s(m-v)\Longrightarrow
\operatorname{Spans}(a,m,m,r)
\Longrightarrow\operatorname{Spans}(a,m+1,m+1,r+s+1).
\tag{2}
\]

A border is not enough by itself: the resulting count r+s+1 must equal R_a(m+1). With n=2m+a-2 and sigma=rn-am^2, its exact next slack is

\[
\sigma_1=(r+s+1)(n+2)-a(m+1)^2
=\sigma+2(r-sm)+sa.
\tag{3}
\]

The next-count ceiling condition is exactly 0<=sigma_1<n+2. The following two sections retain both the budget and that exact gate.

## 4. a=4u+1: even nu=1 followed by odd nu=3

Here s=2u, v=u, m=2u+2q, r=aq+u+1. The width-one budget surplus is

\[
r-s(m-u)=q-2u^2+u+1.
\tag{4}
\]

It is strictly positive for q>=ceil(Z_e/3). Indeed

\[
Z_e-3(2u^2-u-1)=16u^3-10u^2-4u+4>0
\]

for u>=3 (in fact for every u>=1).

The next odd width is m+1=2u+1+2q, so its odd-construction block index is q_o=q. Formula (3) gives

\[
\sigma_1=5q-Z_e+4u+2,
\qquad n+2=4q+8u+1.
\]

The lower bound is positive at q>=ceil(Z_e/3). The upper bound is equivalent to

\[
q<Z_e+4u-1=Z_o,
\quad\text{that is, }q\le Z_o-1.
\tag{5}
\]

Thus the width-one bridge covers every following odd width for q=q_0,...,Z_o-1 at exactly its expected count. At q=Z_o the direct odd gamma=1 construction becomes full, and covers every larger odd width.

At the boundary q=Z_o, the width-one candidate has slack equal to its denominator and is one point too large. The gamma=1 count is exactly one smaller and must be used. The two constructions meet with no missing width.

Equivalently, the bridge's mixed count in the odd core is k'=k_e+s+1=3u+2=k_o+1. Its gamma is five and its core dimension is

\[
Z'=Z_o-(8u+1)=Z_e-4u-2.
\]

Its slack is 5q-Z', consistent with the calculation above. This observation is only count bookkeeping; no independent gamma-five rank theorem is assumed.

## 5. a=4u+3: even nu=3 followed by odd nu=1

Here s=2u+1, v=u, m=2u+2+2q, r=aq+3u+3. The width-one budget surplus is

\[
r-s(m-u)=q-2u^2-2u+1.
\tag{6}
\]

It is strictly positive at q>=ceil(Z_e/3), since

\[
Z_e-3(2u^2+2u-1)
=u(16u^2+14u-5)>0.
\]

The next odd width is

\[
m+1=2u+3+2q=h_o+2(q+1),
\]

so q_o=q+1. The next slack is

\[
\sigma_1=5q-Z_e+4u+5,
\qquad n+2=4q+8u+7.
\]

Its lower bound is positive at q>=ceil(Z_e/3). The upper bound is equivalent to

\[
q\le Z_e+4u+1=Z_o-2.
\tag{7}
\]

Hence the bridge covers q_o=q_0+1,...,Z_o-1. At q=Z_e+4u+2=Z_o-1, its following odd width has q_o=Z_o and the direct odd gamma=1 construction becomes full. Again the bridge's candidate is one point too large exactly at that boundary, and the direct odd count is the required smaller count.

There is therefore no gap between the bridged odd widths and the entire odd stable tail. Every even width was already covered in Section 2.

## 6. Relation to the old odd-grid threshold and the seed list

In both residue classes,

\[
h_o+2Z_o
=M_o(a)=\frac{a(a-2)^2-(a-2)}2.
\]

Thus the inherited odd-grid theorem could replace the gamma=1 input in the preceding gluing if desired. The actual gamma=1 row theorems give a second route to exactly the same boundary. This does not change the strict ceiling gates at the switch.

The exact two-parity anchor set A(a) from the independent seed-reduction theorem remains

\[
\{a,a+1\}\cup\{m\ge a+2:R_a(m)<R_a(m-2)+a\}.
\]

With the six-detector inputs now independently checked, only anchors with m<M_e(a) can remain necessary for the assigned square target. No anchor with m>=M_e(a) needs a new rank certificate. The remaining first dimensions are still unbounded, so this is not a global finite reduction in a.

For each fixed a, quotient-plateau jumps still enumerate the remaining anchors exactly, with the proved bound |A(a)|<=ceil((a-2)sqrt(a))+2. Removing the stable tails does not by itself prove the earlier anchors or justify finite extrapolation in a.

## 7. Examples are consequences of the formula

| a | M_e(a) | M_o(a) |
|---:|---:|---:|
| 13 | 258 | 781 |
| 15 | 416 | 1261 |
| 17 | 630 | 1905 |
| 19 | 908 | 2737 |

These endpoints come from exact formulas. The arbitrary-a conclusion is the proof above, conditional only on the explicitly named geometric inputs, rather than a scan over these examples.
