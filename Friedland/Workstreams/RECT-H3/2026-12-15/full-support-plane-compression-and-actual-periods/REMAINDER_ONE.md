# A remainder-one period using overlapping normal groups

**M.** In strict rectangular H3 put \(r=\lceil abc/(L+c)\rceil,\ L=a+b-2,\ E=ab-r,\ h=r-c,\ d=E-L\). Assume
\[
 a\ge5,\qquad 2\le d\le b-2,\qquad E=md+1,\qquad m+d\le b .
 \tag{A}
\]
Then the actual \(r\) tangent spaces span and the established integer-grid bridge applies. This theorem has no aspect cap. No assumption on hypothetical Gale ranks is made. The case \(d=2\) includes all \(b\ge a+3\) with \(E=L+2\) (if \(E\) is even, ordinary one-row groups already suffice).

## Actual normal-space inputs

Use Sections 2–3 of `Friedland/Research/2026-12-04/full-normal-sums-gale-period/PROOF.md` at its fixed proof snapshot. In our notation its \(V\) is \(W\) of dimension \(E\); its normal dimension denoted \(h\) is our \(d\), not \(r-c\). The paper establishes that any \(u\) generic normal spaces \(K_i\) span dimension \(\min(ud,E)\) in the stated range \(2\le d\le b-2\). Its explicit actual-pair model on at most \(b\) distinguished labels gives each \(K_i\) as the graph of an independently arbitrary linear map from a base \(d\)-plane \(K_i^0\) to a common \(\mathbb C^{a-4}\), with common base dimension \(b+d+2\). The base normal ranks are \(\min(ud,b+d+2)\) on simultaneous nonempty opens. These are statements about actual rank-one pair factors, not about independently general normal planes.

## One local witness with overlapping groups

Take a pivot label \(0\), a common set \(C\) of \(m-1\) labels, and \(d\) additional distinct labels \(j_1,\ldots,j_d\). For each \(l\) use the \(m\)-set \(I_l=C\cup\{j_l\}\), avoiding \(0\). There are exactly \(m+d\le b\) distinguished labels including the pivot. Reserve one adjustable graph coordinate, and use the other \(a-5\) to ensure that each \(I_l\) and \(C\cup\{0\}\) gives a direct sum spanning
\[
 W'=W_0\oplus\mathbb C^{a-5},\qquad
 \dim W'=(b+d+2)+(a-5)=E-1=md .
\]
This is possible since each such \(m\)-set spans the base, and the arbitrary graph maps on its normal direct-sum domain can map the base-sum kernel isomorphically onto the extra coordinates. Each rank condition is nonempty open in the same graph variables, so they hold simultaneously. When \(a=5\), the base spans are already isomorphisms and no coordinates are spent.

In \(W'\) the common sum on \(C\) has codimension \(d\), and the pivot and each exclusive normal complement it. Set the graph maps to the final coordinate equal to zero on \(C\) and on the pivot. Independently choose the final graph functional on each exclusive normal. The last-coordinate functional of the graph hyperplane \(\sum_{i\in I_l}K_i\), restricted to the pivot, can therefore be any functional on the \(d\)-dimensional pivot plane: project the pivot to the exclusive plane along the common sum, which is an isomorphism. Choose these \(d\) restrictions independent. They are restrictions of hyperplane defining functionals up to sign. Thus the overlap witness gives \(d\) independent restrictions for generic actual pairs, by nonvanishing of the pivot minor in normal-space charts.

## Span stabilization transfers the witness to disjoint groups

For fixed pivot \(0\), each \(m\)-set \(I\) avoiding it spans a hyperplane and its defining functional restricts to a nonzero line \(\lambda_I\subset K_0^*\), because the \(m+1\) normals together span \(W\). At a generic point define \(F(k)\) to be the dimension of the span of \(\lambda_I\) over all \(m\)-sets contained in a fixed \(k\)-set of nonpivot labels. By permutation symmetry and finitely many open rank tests this depends only on \(k\). We have \(F(m)=1\) and \(F(r-1)=d\) by the overlapping witness.

If \(F(k)=F(k+1)\), any two \(k\)-sets differing by one label give the same subspace: their spanning spaces lie in the span for the union of size \(k+1\), and dimensions agree. The graph of \(k\)-sets under single swaps is connected, so every \(k\)-set gives the same subspace. Every \(m\)-set is contained in one of those \(k\)-sets. Hence \(F(r-1)=F(k)\). Thus \(F(k)\) grows by at least one until it equals \(d\), and it equals \(d\) for every \(k\ge m+d-1\).

Greedily select \(d\) pairwise disjoint \(m\)-sets with independent pivot restrictions: after choosing \(l<d\), discard their \(lm\) labels, and use a restriction outside the span already chosen. The number of remaining nonpivot labels is at least \(m+d-1\) because \(r\ge E+d-1\). This last inequality is automatic from (A): it amounts to \(ab\ge2L+3d-1\), and
\[
 2L+3d-1\le2a+5b-11\le ab .
\]
For the final inequality use \(a=5\) directly; for \(a\ge6\), use \((a-5)b\ge(a-5)a\ge2a-11\). There are no hidden bounds on the pivot repetitions. By symmetry, each prescribed grouping of \(E=dm+1\) labels into a pivot and \(d\) disjoint \(m\)-sets has the nonzero independence minor on a nonempty generic open.

## Genuine Gale assembly

On such a group use \(d\) Gale rows: each of the disjoint \(m\)-sets is supported on one row with coefficients one, and the pivot is in all \(d\) rows with coefficients one. In the kernel, the pivot value is annihilated by each of the \(d\) independent restrictions; it vanishes. Then each remaining row is a direct sum of its \(m\) normal spaces. Thus the block is injective (in fact square).

The critical budget is \(rd\le hE\), since \(hE-rd=rL-cE\ge0\). Divide the \(h\) rows into \(\lfloor h/d\rfloor\) full \(d\)-row groups of capacity \(E\) labels, and \(h\bmod d\) single rows of capacity \(m\) each. This gives exactly \(\lfloor hE/d\rfloor\) label positions, enough for \(r\). Underfilled blocks are restrictions of full injective blocks and their rank opens hold on the same generic pair family. A block can be witnessed by auxiliary actual labels within the original \(r\) as \(r\ge E\), without requiring their use in that block. The resulting direct-sum Gale map is injective. Its rank minor persists under a generic change to a full row-rank matrix; choose actual third marks spanning its kernel. Any tangent annihilator gives \(F_i=Tz_i\in K_i\) in the Gale kernel, so must be zero. The integer conclusion uses the existing full-tangent interpolation bridge.

## Comparison to the December 6 receiver-dominance period

The archived `Friedland/Research/2026-12-06/receiver-dominance-period/PROOF.md` uses \(E=md+1,\ m\ge3\) and capacity \(m+1+m\lceil(d-1)/m\rceil\le b\). Here \(m\ge3\) is automatic: \(E=L+d\) and \(d\le b-2<L-1\) imply \(E>2d+1\). For \(a\ge5\) the new condition \(m+d\le b\) is no stronger than that earlier capacity and is sometimes strictly weaker. The proofs differ: the December 6 argument uses disjoint receiver dominance and source relations, while this one uses overlapping graph freedom and symmetric span stabilization. In particular \(d=2\) had capacity \(2m+1=E>b\) in the old criterion but is admitted here at \(b\ge a+3\). This is a comparison of these particular proofs, not an audit of disjointness from every archived result. The theorem does not cover all remainders or normal dimensions.
