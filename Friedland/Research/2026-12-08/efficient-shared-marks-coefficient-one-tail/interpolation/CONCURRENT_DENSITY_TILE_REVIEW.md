# Targeted review of the concurrent density tile result

## Reviewed snapshot and scope

This review concerns the concurrent `density-parametric-rectangular-tiles` entry observed at main commit `64aad3766b9d516407044e3d924dc425c542e3f6`. The supplied condensed proof has Git blob `53b5a97163a1f77618ade46c03796e984fc855a2`. The reviewed local sources are:

| Source | SHA256 |
|---|---|
| [Concurrent proof](../sources/CONCURRENT_DENSITY_TILE_PROOF.md) | `81f4112573a3b8224382e8ca4ad09937f06bfcb3d518c8fc66f85a0926cab994` |
| [Concurrent execution audit](../sources/CONCURRENT_DENSITY_TILE_AUDIT.md) | `b7f2e06ac0fae640f03000c647a255f82225bd82d31ecf221be57a76398ec1ea` |

This is a targeted mathematical scope and compatibility review of these two sources. It does not replay the 129 finite-field templates, inspect all separately supplied raw scripts, or establish priority against the literature. The new result is not a dependency of the coefficient-one tail proved in [the present main proof](../PROOF.md).

## Exact local statement

For integers

\[
b\ge8,\qquad c\ge b,\qquad b<t\le\lfloor10b/7\rfloor,
\qquad E\ge0,
\]

the concurrent theorem asserts generic conormal dimension

\[
\bigl[3bc-t(b+c+1)-3E\bigr]_+
\]

for the sum of \(t\) full affine Segre tangent spaces in
\(\mathbb C^3\otimes\mathbb C^b\otimes\mathbb C^c\), together with \(E\) first-axis-only arms \(\mathbb C^3\otimes y_j\otimes z_j\) at generic external pairs. Here \([x]_+=\max(x,0)\). “Generic” includes the required common-open choices of the marked factors and external pairs; it does not assert that every specialization has this rank. The range permits \(t>c\).

The proof describes a finite-template reduction for a parameter \(n\ge1\), with widths \(W=6n+3\) and surplus \(U=3n\). Its logical conclusion for arbitrary \(n\) is conditional on certifying that parameter's finite list. The executed uniform theorem is the **\(n=3\) case**, giving density \(10/7\). It does not establish every density below \(3/2\).

The key numerical side condition does follow from the stated theorem range: writing \(t=b+u\), \(7u\le3b\) and \(b\ge8\) imply \(b\ge2u+2\). Otherwise \(b\le2u+1\) gives \(u\le3\) and \(b\le7\). The described diagonal/cross decomposition preserves the actual marked factors. Each nonzero local minor is a polynomial in that common parameter space; a finite product gives simultaneous nonvanishing. External probes supported on the tiles can be allocated with full three-dimensional decrements because all but at most one tile have corank divisible by three. The separate rectangular enlargement addresses arbitrary \(c-b\), not merely multiples of three.

The execution audit reports 95 square/cross and 34 rectangle/gadget certificates over GF101, totaling 129, with all required probe prefixes checked. A nonzero modular minor gives a nonzero integer minor and hence a complex witness. Interrupted runs were resumed, ten failed specializations were replaced, and an independent original-row sweep completed only 21 cases before interruption. These are execution reports from the pinned source; this review adds no claim of a full second replay. The reported arithmetic Lean work does not constitute acceptance of the geometric theorem or of the assigned parent.

## Global application: the remaining mixed maps are explicit

The near-balanced application assumes

\[
a\ge9\text{ odd},\quad a\le b\le c\le b+a-2,
\quad 11c\le10(a+b-2).
\]

With

\[
r=\left\lceil\frac{abc}{a+b+c-2}\right\rceil,
\quad p=\frac{a-3}{2},\quad L=b+c-2,
\]

\[
T=\lfloor2r/a\rfloor,\quad
U=\min\{\lfloor3r/a\rfloor,\lfloor10b/7\rfloor\},
\quad k=r-pT-U,
\]

the source obtains \(0\le k\le p+1\) and the **partial** conormal dimension

\[
p\,[2(bc-r)-LT]_+
 +[3(bc-r)-LU]_+\ \le kL.
\]

The bound is consistent with the stated counts: if
\(S=r(a+L)-abc\ge0\), a size-\(d\) group's raw corank is
\(L(dr/a-x)-dS/a\); its positive part is at most
\(L(dr/a-x)\), and the deficits sum to \(k\). The cap on \(U\) can remove at most one point, as the proof states. The generic long-arm maps supplied by the remaining \(k\) common mixed points have **not** been proved jointly injective merely by this count.

Consequently the whole strip is not closed. Full span follows when \(k=0\), or when the source's separate sufficient no-mixed allocation holds: \(a=2P+3Q\),

\[
t_2=\max\{2,\lceil2(bc-r)/L\rceil\},\qquad
t_3=\max\{3,\lceil3(bc-r)/L\rceil\},
\]

with \(t_2\le b\) if \(P>0\), \(7t_3\le10b\) if \(Q>0\), and \(Pt_2+Qt_3\le r\). Earlier local theorems supply the cases below the new overmarked range. Only an actual full-span conclusion permits the subsequent generic-rank and bounded-original-minor conclusions.

For squares \(b=c=m\), the strip condition is exactly \(m\le10(a-2)\). The arithmetic scan's additional cases compare specified sufficient criteria. They are not a count of new literature results or a proof of all formats in that strip.

## Relation to this bundle and earlier graph constructions

The present coefficient-one result has uniform onset
\(M(a)=a^2+\sqrt{7/2}\,a^{3/2}+O(a)\). Its shared-core detector, incidence, and arithmetic arguments do not invoke the concurrent tile theorem. The concurrent strip is a different, linear-width region; neither result supplies the missing arbitrary mixed-map theorem for the other construction.

The earlier intermediate graph theorem has local parameters
\(b=2s+e\), \(t=3s\), \(c\ge\max\{b,3s\}\). In its overmarked subrange \(e<s\), it overlaps the new local range when \(b\ge8\) and \(s\le10e\). The new \(10/7\) theorem therefore subsumes some graph cases but not those approaching density \(3/2\); it also permits \(t>c\), which that graph theorem does not. This is a comparison of stated ranges, not a priority claim.

The [equal-reserve obstruction](../arithmetic/EQUAL_RESERVE_CORE_OBSTRUCTION.md) concerns the specific family with the same fully unused reserve in all three core factors. It is not an obstruction to the ambient tensor format. Thus any concurrent full-span examples below \(a^2\) are compatible with that obstruction: the tile construction uses a different marked family. Indeed \(10(a-2)<a^2\) for every \(a\ge9\). The older dimension-budget obstruction to pure pair/triple allocations at \(m=a^2\) is also unaffected; better exact local ranks cannot exceed that budget, and this concurrent strip does not contain \(m=a^2\).

## Conclusion and frozen files

The pinned concurrent statement is compatible with the present coefficient-one theorem and with the scoped obstruction results. No change to the current mathematical claims is required. Preserve the concurrent ledger entry, and keep the assigned original Friedland square parent **OPEN**. No whole-strip closure, all-\(n\) template theorem, exhaustive literature verification, or geometric Lean acceptance follows from the reviewed sources.

This additional review leaves the previously frozen files unchanged:

| File | SHA256 |
|---|---|
| [Main proof](../PROOF.md) | `8225bc8e69b0a6a5b2ed86fd9c7f2c37a740afbbfe8e4a880d4b88c16e6d79af` |
| [Final independent review](FINAL_INDEPENDENT_REVIEW.md) | `8f47effc9fa8b545e36f8129cd81c967b13c9ef3777a29903347df1d9331b968` |
