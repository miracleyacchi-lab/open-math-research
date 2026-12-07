# Exact group budgets and the scope of the inherited partial theorems

2026-12-08 JST. This records the arithmetic part of the pre-tail audit. It is a limitation of specified grouping constructions, not a claim that the corresponding tensor formats are defective. The new intermediate graph theorem and the concurrent overmarked-square theorem have their own stated domains.

## 1. The exact allocation test for arbitrary group dimensions

Take a format with dimensions n,b,c and a total of r full tangent points. Split its first factor into groups of dimensions d_i, with sum d_i=n. Put t_i own points in group i, with sum t_i=r. Every other point contributes a first-factor-only arm to that group. Counting the dimensions of these actual local arms gives the necessary inequality

\[
d_i bc-t_i(d_i+b+c-2)-d_i(r-t_i)
=d_i(bc-r)-t_i(b+c-2)\le0.
\]

Write

\[
L=b+c-2,\qquad x=(bc-r)/L.
\]

Thus every group must receive at least ceil(d_i x) own points. In the subrange x>=0, the exact dimension-count allocation criterion is

\[
\boxed{\sum_i\lceil d_i x\rceil\le r.}
\tag{1}
\]

When the pertinent local partial-tangent theorems attain their expected dimensions, and their range hypotheses hold, (1) is also sufficient: distribute any extra points and intersect the nonzero local minors on the common irreducible actual-factor space. Without those local theorems, (1) remains only necessary. If a permitted local theorem has a stricter own-point cap or a defective partial rank, those restrictions must be imposed separately.

Let sigma=r(n+b+c-2)-nbc. The precise total room for rounding is

\[
r-nx=\sigma/L,
\qquad
\boxed{\sum_i(\lceil d_ix\rceil-d_ix)\le\sigma/L.}
\tag{2}
\]

At a perfect point sigma=0, every d_i x must be an integer. Since then x=r/n, its reduced denominator is

\[
q=\frac n{\gcd(n,r)}.
\]

Every group dimension must be divisible by q. In particular, a bounded list of allowed small group dimensions cannot address every perfect format through this allocation alone. This explains why changing a local rank theorem does not remove all global rounding obstructions.

## 2. Closed form for any mixture of pairs and triples

Suppose n>=3 is odd. Put

\[
u=\lceil2x\rceil,\qquad v=\lceil3x\rceil,
\qquad\Delta=2v-3u.
\]

Checking the fractional part of x on the intervals with endpoints 0,1/3,1/2,2/3,1 proves Delta belongs to {-2,-1,0,1}, with endpoint values taken by the ceilings themselves. If q groups are triples, q is odd and

\[
1\le q\le q_{\max}=2\left\lfloor\frac{n-3}{6}\right\rfloor+1.
\]

The least total own-point count for that q is

\[
B(q)=\frac{(n-3q)u}{2}+qv
=\frac{nu+q\Delta}{2}.
\]

Therefore the optimal dimension-count budget is exactly

\[
\boxed{B_{\min}=\frac{nu+q_*\Delta}{2},\quad
q_*=\begin{cases}1&\Delta\ge0,\\q_{\max}&\Delta<0.\end{cases}}
\tag{3}
\]

Formula (3), combined with the exact critical ceiling for r, is an all-parameter test. It requires no scan over numbers of groups. The minimum triple threshold v may be replaced by a larger threshold when a local theorem requires it; the same linear optimization applies, although the displayed four-value list for Delta then need not apply.

## 3. Why the earlier ordinary and overmarked ranges alone gave no odd squares

Here the precise inherited source is `../../higher_surplus/sources/CONCURRENT_EXACT_TRIPLE_PROOF.md`. Its triple ranges are ordinary 3<=t<=b and overmarked 2b-1<=t<=c. It explicitly excludes the intervening range and t>c. The conclusion of this section concerns only those ranges, before the new graph construction and the separately pinned concurrent overmarked-square extension in `../sources/CONCURRENT_OVERMARKED_SQUARE_PROOF.md`.

Let a,m be odd, a>=7, m>=a, and let

\[
r=\left\lceil\frac{am^2}{a+2m-2}\right\rceil.
\]

If the a-axis is split, then b=c=m and the necessary triple threshold is

\[
v=\left\lceil\frac{3(m^2-r)}{2m-2}\right\rceil>m.
\]

For the strict inequality, the real critical ratio is at most m^3/(3m-2), and

\[
m^2+2m-3\left(\frac{m^3}{3m-2}+1\right)
=\frac{4m^2-13m+6}{3m-2}>0.
\]

Thus no ordinary triple can work. The older overmarked range is empty here because it would require 2m-1<=t<=m.

If an m-axis is split, put b=a,c=m and x=(am-r)/(a+m-2). Then

\[
\frac a3<x<\frac a2,
\qquad a<\lceil3x\rceil\le2a-2,
\qquad\lceil2x\rceil\le a.
\tag{4}
\]

For the first lower bound, substituting r<am^2/(a+2m-2)+1 reduces it to the positive expression

\[
\frac{a(m^2-(a-2)^2)}{a+2m-2}-3;
\]

this is increasing in m>=a and at m=a equals (4a^2-13a+6)/(3a-2)>0. For the upper bound, r is at least its defining rational value, so x<=am/(a+2m-2)<a/2. This also proves the remaining claims in (4). For m>=a+1, the necessary triple threshold is at most m, so it is exactly in the earlier missing intermediate range.

One might increase every triple allocation to the old overmarked lower threshold 2a-1, when c permits it. This cannot fit the critical point budget. Writing sigma=r(a+2m-2)-am^2, we have 0<=sigma<a+2m-2. Since u=ceil(2x)<=a, the cost increases with the number of triples: 2(2a-1)-3u>=a-2>0. Even the least costly choice of one triple has

\[
\begin{aligned}
B-r&\ge2a-1-3x-\frac{\sigma}{a+m-2}\\
&>2a-1-\frac{3a}{2}-2=\frac a2-3>0.
\end{aligned}
\]

This proves the older zero-coverage observation uniformly for odd squares, rather than inferring it from a finite enumeration. It does not apply to new intermediate or t>c theorems.

## 4. Local obstructions are distinct from allocation obstructions

The expected intermediate partial-corank formula is itself false in general. The proof and characteristic-zero witnesses in `../triple/INTERMEDIATE_REDUCTION_AND_OBSTRUCTIONS.md` give conormal dimensions two at (b,c,t,E)=(3,4,4,1), and one at (3,5,4,3), in place of the naive counts one and zero. The former is also identified in Abo--Ottaviani--Peterson, *Induction for secant varieties of Segre varieties*, proof of Lemma 3.15, https://arxiv.org/pdf/math/0607191 . Consequently no allocation improvement licenses a universal expected local-rank assumption.

Conversely the same note proves an allocation obstruction at m=a^2 for every odd a>=13 under either axis permutation, even under hypothetical optimal local partial ranks. Thus a correct local theorem can still fail to settle the required global format by pairs and triples alone.

The new `INTERMEDIATE_GRAPH_TRIPLE_THEOREM.md` supplies a rigorous positive local family with t divisible by three, an actual every-prefix probe schedule, and common-mark compatibility. Its critical-divisibility global family escapes the perfect-case rounding obstruction because r=ns gives x=s integral.

## 5. Scope of earlier full-format results and the next missing input

The prior all-range even-first-dimension square closure concerns a even, a>=4, and square long dimensions m>=a. Its statement does not supply arbitrary rectangular partial-tangent assertions with outside arms. Applying it to a child with a different partial-arm profile would require a separate argument. Likewise, the published cube rank formulas alone do not meet the partial-secant and abundance hypotheses of the Abo--Ottaviani--Peterson induction statements; see Definition 3.2 and Theorems 3.4--3.5 of the cited paper.

Accordingly the next general pre-tail input must address both features: an actual local theorem beyond the proven graph family, and an allocation or shared-long-arm construction that retains the small critical rounding budget. Larger odd first-factor groups can help only when their own exact partial ranks and the divisibility condition (2) are controlled. No assertion is made here that all other near-diagonal or pre-tail formats remain uncovered; the previous and concurrent sufficient families retain their stated scopes.
