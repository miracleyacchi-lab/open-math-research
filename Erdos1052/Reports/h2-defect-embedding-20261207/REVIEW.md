# Mathematical review, scope, and provenance

2026-12-07 JST.

## Outcome

No proof of the assigned H2, no uniform bound on X or a, and no unconditional fixed-e finiteness theorem is claimed. There is no new finite exclusion catalogue. The exact target is unchanged from Git blob b9ea54b770ec502f2dc5884bfa3e4178546b9985.

The positive new result is the finite-branching termination theorem for **all** complete prime-forest histories whose intermediate defects lie in a fixed interval [1,D]. Its application to arbitrary actual terminal forests requires a scheduling or other uniformity assertion that is not proved here. The signed-source penultimate lower bound and the pure-leaf lower bound make two obligations of that assertion explicit.

## Independent review of the bounded-defect theorem

The full manuscript deep_fixed_e_attempt.md was reviewed independently by /root/continuation_audit and by the parent. The checks included:

1. The defect identity uses the complete child set and the product of all other roots; no root is silently discarded.
2. The pure-leaf inequality follows from a congruence and positivity. Its bound on the number of distinct pure leaves, and the bound X on charged leaves, hold without a prescribed support size.
3. Edge counting gives finitely many branching events once leaf births are bounded. The eventual pure-unary regime therefore follows from an assumed infinite history; it is not a hypothesis of the theorem.
4. The cofactor inequality uses 2^k>2D, h<k, and the positive integer z. The identities 2^h z=delta' q+delta and zCB=delta^2+delta'2^(k-h) were checked directly.
5. A root q>4D^3 permanently excludes all other updates. The other-root product B is not assumed bounded before this deduction.
6. Fixed CB gives a unique predecessor for every odd next defect. The finite graph's eventual periodicity, and the affine permutation modulo an old prime, imply an actual composite later label.
7. Finite branching is proved separately before König's lemma is used. Consequently the result is finiteness of the full history tree, not merely the absence of infinite nested chains of completed solutions.
8. Effective candidate bounds and decidable primality make exhaustive enumeration a terminating algorithm for each fixed X,Y,D. This is a computability conclusion, not a numerical H2 cutoff.

The independent reviewer reported no mathematical correction to the full theorem. The original working manuscript was frozen as Git blob 641af151f1805b216c52d25cee8d2da2ffde09a9. The packaged copy only normalizes source links; it does not change the mathematical text.

The Japanese synthesis was separately reviewed. Its theorem statement was corrected to state the exact domains X>=0,Y>=1,D>=1 explicitly, and two wording ambiguities were removed: an infinite range of exponents is not a claimed infinite family of actual solutions; finite structured trees are not a finite set of all such trees. These edits preserve the theorem proved in the full manuscript.

## Independent review of the other arguments

The structural manuscript was independently reviewed by /root/edit_rigidity and by the parent. The use of Kruskal's labeled tree theorem, exact preservation of total positive charge, and the reverse frontier recurrence were accepted in their stated scope. Prime identity is not preserved by the numerical label order. The examples refuting local monotonicity are not represented as actual terminal solutions.

The all-size signed-source lower bound was independently checked by /root/continuation_audit. It applies to every actual endpoint with a=2s and odd s>=3, regardless of e. It does not cover every dyadic class of a and does not assert that an unbounded actual family exists.

The global-source manuscript was fully read by /root/continuation_audit and by the parent. The path product estimate and the source-root partition identities were checked. The 37-prime local control is deliberately outside (E) and H2: 13 would be supplied both by 5^18+1 and by 103+1. The broad local-gap obstruction had already appeared in the ledger, and is not counted again as a newly discovered general result.

The parent read the full diagonal-extension note. For each fixed old endpoint, its nonpersistent loss is eventually exactly fixed. The source-scale rate stated there is a necessary condition for the proposed overlap estimate, not a consequence of pointwise convergence. The scalar and singleton diagnostics in that note are explicitly not genuine exact endpoints.

## Arithmetic checks

The supplied scripts use exact Python integers and fractions. They check the algebraic identities, threshold constants, finite predecessor graphs, affine modular returns, and complete factorizations of three known exact (E) controls. The checks do not establish the infinite-history theorem; its proof is the preceding mathematical argument.

The known controls have (a,e)=(2,1),(6,1),(18,4), all outside H2's e>=41 range. Their minimum peak defects over all bottom-up orders are 1,3,2389. No newly searched H2 exponent range is being reported.

The global local-control script proves primality of its listed small labels by complete trial division and checks every successor row, path product, and the explicit source collision.

## Prior-work comparison

The current ledger was reread at the start, at blob a04f802883b1003054ce77899c53154536e388f8. It was checked again during packaging and was unchanged at that point, while unrelated research commits had advanced main. The report is added without replacing those concurrent changes.

The single-ray periodic/composite mechanism, the common-core defect identities, signed-source factorization, source-tail continuity, and the two-path rational-gap theorem are inherited. The additional bounded-defect argument consists of the unavoidable pure-leaf cost, the cofactor comparison, permanent exclusion of competing roots, and finite-branching termination. No claim of worldwide priority is made.

The final focused attempts did not remove the defect cap or produce a global X bound. Exact terminal return permits a large penultimate defect to cancel. Mod-3 signatures and signed scalar phase constraints do not by themselves enforce a bounded X. The existing archive already records the latter limitation; no new scalar diagnostic is counted as progress.

The parent read the final return appendix in full. Its universal last-row identity is algebraically exact, including cancellation of the last row's five-charge. The complete factorization data for the a=18,e=4 control give the pure unary last step 3543 -> 1. This refutes a proposed requirement of positive five-charge at every downward return, not a possible H2-specific uniform bound. The inequality retained without a defect cap explicitly depends on the unknown defects, and is not used as a uniform estimate.

## Verification limits

This is a paper proof with independent mathematical reviews and exact arithmetic regression checks. No Lean kernel was run for a new theorem. No official LefttoSolve proof submission, assignment change, or lease operation is included. A report commit or ledger append records the work; it does not certify that H2 has been solved.
