# Upper35: entire first-axis-13 strip

Base b620ca32733ff9acba491b58f05e70c311a63c97, relative to the official
strict H3 target. The fixed proof's UPPER35.md specifies the region;
the Lean argument here replaces its marked-record exit by actual split
gluing and ordinary checked geometry. No analytic marked-fan condition
is silently treated as a theorem.

**M (Lean)** RectangularH3.SplitBatch27.Upper35.grid13 / span13:
for Strict 13 b c, 35≤b≤64, 2L≤c+5, 3b<deficit 13 b c, prove GridSpan
at exactly expected 13 b c and hence SpanAt. No parity or other condition.
The proof passes from each format to plateauTop below Upper−1 using
plateauTop_spec, proves the bound E≤abL/(3L−5), and checks exact
membership in the compact endpoint list. The simple branch uses two
spare budgets, matching, or the two-plane theorem. Otherwise each
typed Route is realized by the literal augmented-tangent gluing,
then the GridSpan projection returns to the original c. All factors
remain chosen before the arbitrary target, with the original grid bound.

**C (scope count only)** 2,071 nonempty rank intervals representing
2,530 triples. The simple tests cover 258 intervals (326 triples);
1,813 further endpoints (2,204 triples) use compiled split derivations.
All 14 modules compiled and the final theorems use only propext,
Classical.choice and Quot.sound. Reproduce counts with python3 census.py.
Counts are independent of the proof of coverage.

**O** No claim for all a=14..24 from this packet, larger or smaller
axes, full H3, or the official checker. The shared new split modules
are supplied in the Wave27 upper34 packet, not duplicated here.
