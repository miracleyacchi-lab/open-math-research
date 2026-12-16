# Wave 27: mixed owner planes without padding

**M (SkolemLocal27).** Transport 3s+1-head exterior cells to arbitrary owner labels even for the coupled residue (2,j), including transposition.

**M (MixedAllGeometry27).** Both admissible head orders in a mixture of arbitrary numbers of 2- and 3-planes; direct global GridSpan by disjoint honest owner labels and a shared polynomial specialization.

**M (MixedOptimal27).** Give a constant-size decidable GridSpan constructor in all three orientations, minimizing both admissible local budgets and the count exchange. Its optimality is within the indicated two-/three-plane budget, not arbitrary H3.

**M (Wave27OptimalClosure).** The official exact target is equivalent to the old short obligation and three narrower residual obligations after the homogeneous and optimized heterogeneous cuts. Arbitrary previously established replacements for the short part and other certified gates are supported. Importantly, neither implication assumes H3.

**M (SteinerRounding27).** The mark cost for the efficient triple owner count q is exactly ceil(cq/3), with no padding loss. The mark proof uses at most two repairs p=ceil(2q/3), because for admissible q, 3p≤2q+1.

**M (SteinerUnpadded27).** The efficient unpadded arithmetic gate (7≤q≤a≤b, admissible q, c≠1, 3ab≤3r+qL, cq≤3r) gives actual GridSpan, including every aligned head 3ab=q(L+c) for the true ceiling r. Also proves that the Wave26 Bose mixture implies the optimized heterogeneous gate.

**M (SkolemBreakArith27).** Old-method obstructions: transposed local owner costs, original-orientation rounding loss, and pair counts.

**M (SkolemBreak27).** For 7≤a, a≡1 mod6, b≥2a+1 odd, c=2b−a+2, 3∤c, the strict long nonperfect target is proved. AllSteinerCertified, Bose.MixedPlaneCertified, Wide.Certified, Wide.OddCertified each fail in all three orientations. In particular a=6n+1, b=a+6k+2, c=a+12k+6 with k≥n≥1 is an unbounded subfamily. No noncoverage assertion about unrelated methods.

**C.** All statements are checked Lean proofs, not extrapolated enumerations. No finite arithmetic sample is a premise.

**O.** The three residuals and prior short obligation in SubmissionWave26.official_target_iff_constructed27 still require full proofs. This does not claim independent replay of every transitive import or official acceptance.
