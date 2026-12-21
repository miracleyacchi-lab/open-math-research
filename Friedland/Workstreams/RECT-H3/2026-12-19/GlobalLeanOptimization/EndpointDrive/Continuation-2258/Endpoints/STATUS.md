# Actual cumulative scope refinements (P27/P28)

Input research commit 29577c5578e578cc05ca1ce9b8e746d038e61f20 (P25).
Both canonical steps descend from the accepted adaptive quota P26; the standalone P25-only OddSecond module is only a producer and not the selected summary root. All prior cuts and all intermediate Cap tests remain in the nested afterHit scopes. No H3Exact proof for the entire remaining domain is claimed.

* RectangularH3.Backwards107.official_after_adaptive_second_2258 : H3Exact ↔ Ends scopeAfterAdaptiveSecond2258
  * Scope is afterHit scopeAfterAdaptiveBalanced2258 secondActualHit2258.
  * For f = E − L = 2, hit if the original odd construction applies (5≤a, a+b odd, m=(a+b)/2≥9, b≥m+2), OR if a≥13 and the original natural-number slack inequality (R−c)(L % 2) ≤ R L−E c holds.
  * Apply the frozen Four.odd_shared_large_grid_1000 or AxisGraph.strict_two_grid, respectively. Outside the older Case3a half-width route, neither geometric theorem needs 2E≤3b.
  * Strict 5.282s, peak 3,170,596 KiB; independent 2.037s, peak 2,726,648 KiB; only propext/Classical.choice/Quot.sound. Source 02c64c5a59b3c95203753aa62f6f3b98ac2ebccd765870c6911c9330f4446ff2; object 54698a29cc60977de90d280ff4823ae59a24995fab12ff87c922a70212c149df.

* RectangularH3.Backwards107.official_after_adaptive_remainder_2258 : H3Exact ↔ Ends scopeAfterAdaptiveRemainder2258
  * Scope is afterHit scopeAfterAdaptiveSecond2258 remainderActualHit2258.
  * For f = E − L (Nat), hit exactly where 3≤f, 2f≤L, and (R−c)(L % f) ≤ R L−E c (Nat inequality). No claim outside those actual hypotheses. Old route cutoffs a≥13, f≤9, 2E≤3b do not occur in AxisGraph.strict_remainder.
  * Strict 4.875s, peak 3,171,652 KiB; independent 2.133s, peak 2,726,784 KiB; standard three axioms only. Source 4a1848cc24566c2225980b750d4375baf71abf591ba5090dd8d6c624aa464678; object d1bbfab275f68b9153aa91ffc0d0f8e1cd91246fc513b56c66fd238caaead90f.
  * This is a general cut, not new finite geometry. Actual eliminated region at each step is the corresponding prior Strict + Scope + Cap + Hit; overlapping old cuts do not generate new points. The two formulas are disjoint (f=2 vs f≥3). The complement still requires proof.

Replay new modules only when missing (never re-check accepted modules as a default). In dependency order: OfficialOddSecond2258, OfficialAdaptiveSecond2258, OfficialAdaptiveRemainder2258; literal evidence is separate and may be checked after the relevant root. `bash replay.sh MODULE` uses the adaptive canonical Strict path and its single merged regular K root. Compare precursor hashes in BaseSHA256SUMS before consuming cached olean. Log receipts separately list source/olean/Strict/K hashes. No additional library, raised cap, official submission, D8 revalidation, or new finite divisibility table was used.

## Nonvacuity and survivor checks (accepted independently)

* P27: RectangularH3.Backwards107.odd_second_13_16_166_live_2258 and integer_second_13_15_155_live_2258 prove Strict and old P26 Scope+Cap. The corresponding grid theorems have exact types GridSpan 13 16 166 179 and GridSpan 13 15 155 167; corresponding excluded theorems conclude ¬scopeAfterAdaptiveSecond2258. Both have E−L=2 and violate the old half-width guard. The first genuinely uses the odd gate, the second cannot hit the odd gate. The earlier Strict attempt tripped the unused-tactic linter only; its exact source and failed logs are separate in Diagnostic and were not counted.
* P28: RectangularH3.Backwards107.remainder_14_18_159_live_before_cut_2258 proves P27 Scope+Cap; remainder_14_18_159_grid_2258 : GridSpan 14 18 159 212; remainder_14_18_159_excluded_2258 : ¬ scopeAfterAdaptiveRemainder2258 14 18 159. L=30,E=40,f=10 and exact slack 0. This example is not inside the former f≤9 region or former high half-width gate.
* P28 still-live exact Scope+Cap for BAND (13,13,95) and G29 (25,47,75): same actual canonical inputs, not separate old roots. These are genuine residual obligations, not GridSpan.
* Guards used were unchanged: -j1 -M3350 warningAsError, strict 22 seconds and independent 17 seconds per module, shared lock and 4,450,000 KiB floor. Actual evidence timings and waits are in log files (all checks on both new literal modules are accepted).
