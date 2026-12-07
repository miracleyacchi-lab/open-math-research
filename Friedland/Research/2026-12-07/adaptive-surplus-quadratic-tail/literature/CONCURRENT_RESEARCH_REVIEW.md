# Review of the concurrent exact-three-dimensional marked-tangent result

2026-12-07 JST. Targeted dependency and overlap review by `literature_audit`. This is not an independent replay of the concurrent finite certificates.

## Pinned source

The reviewed source is the copy at `../sources/CONCURRENT_EXACT_TRIPLE_PROOF.md`, pinned to:

https://github.com/miracleyacchi-lab/open-math-research/blob/0142a522a6bccbad82c08efdb04424d00852f88b/Friedland/Research/2026-12-07/exact-triple-tile-rectangular/PROOF.md

Its SHA256 is `afd7074e4fabcb2cb67b38886715070fc0138400ab8294082053972c5b7646c1`; its Git blob is `5ef2354390f3b1944398b389fcec212e8a012c58`.

## Exact scope of the concurrent assertion

For first dimension three, it studies t full tangent spaces together with E first-factor-only arms. In the range `3<=t<=b<=c`, its stated generic corank is

\[
\bigl[3bc-t(b+c+1)-3E\bigr]_+.
\]

The proof partitions the residual cell space into finitely many tile types. It reports 34 exact modular templates whose successive probe prefixes attain the expected ranks. The nonzero minors lift to characteristic zero, and their nonempty opens meet in common marked first-factor parameters. This is a proposed finite reduction for arbitrary t,b,c in the stated range, not an inference from the rectangular format scan. It also gives separate formulas at t=0,1,2 and in the overmarked range `2b-1<=t<=c`; it expressly leaves intermediate overmarking and t>c untreated.

Its full-tangent application splits a chosen first axis into dimensions two and three, uses the previous pair theorem and the new triple theorem, and checks explicit allocation and capacity inequalities. It is a sufficient criterion for a family of rectangles. The source retains the open status of the assigned odd-square parent and distinguishes arithmetic CI checks from geometric formalization.

## Relationship to the adaptive quadratic tail

**There is no dependency in either the new adaptive detector argument or its both-parity arithmetic on this concurrent triple theorem.** Our core has first dimension a and k shared full core tangents, and each head block contributes a simultaneous surplus-gamma Schur map. Its proof uses the explicit scalar gadgets, adaptive Ferrers assignments, Borel fixed point, original cross-head reconstruction and the prior width-one theorem. No concurrent tile, modular certificate or partial-rank formula is invoked.

The two results can overlap on individual full-tangent formats, because both give sufficient conditions for expected generic rank. No assertion of disjoint coverage is warranted from their descriptions. Equally, the concurrent source does not state the arbitrary odd-a both-parity quadratic tail proved here, and its reported finite scan cannot establish such a theorem.

The phrase **"no extra odd square"** in the concurrent source concerns only its comparison with the pair-only allocation criterion in a finite scan: sorted formats with first dimension 5 through 30, second dimension at most 50, and third dimension at most 120. The reported 4,783 additional rectangles are additions to that one sufficient criterion, not a count of newly proved formats relative to all prior research. Those statements should not be promoted to global coverage or priority claims.

In particular, the uniform tail `m>=3a^2` for `a>=13` has m>=507, outside that scan's square widths. The sharper starts here are also outside its square scan: except for the explicitly handled a=15 case, the proven block-index bound gives `L=s+2q>s+2s^2>=78`, while the a=15 start is 416. Thus the quoted finite comparison directly tests none of the present tail formats.

## Review limit and parent status

This review checks the concurrent source's definitions, stated hypotheses, construction architecture and relevance to the new proof. It does not independently certify all 34 templates, the numerical scan totals, or the overmarked proof. Those remain the responsibility of the concurrent bundle's exact certificates and audits.

The assigned parent remains `Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2`, still open. The concurrent main advancement does not change this target or replace the bounded-factor quantifiers used in the present proof.
