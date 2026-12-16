# Upper35: checked row extensions, axes 21 through 22

This supplements the a=13 packet, not a stand-alone replacement for
the geometric endpoint theorem. Source reference b620ca32733ff9acba491b58f05e70c311a63c97,
UPPER35.md, with shared Wave27 U35Compact, U35Endpoint, SplitBatch27,
SplitGridBatch27 and their dependencies.

**M (Lean)** For each fixed axis j in [21,22], U35Reg<j>.lean
constructs the exact hypothesis of the checked generic Upper35.grid
theorem, namely routed<j> : ∀ {z}, z ∈ compact j 30 → Routed z.
That theorem already proves the genuine integer-grid span from this
hypothesis. The data modules use only inductive split constructors.
The exhaustive endpoint equality is rechecked in each row with
decide +kernel. These are actual checked proof components, not a
test of which input triples might plausibly work.

**C** 11443 maximal rank-plateau endpoints representing 17377
strict triples at 35≤b≤64, 2L≤c+5 and 3b<E. Of these 10421 endpoints
(15846 triples) take the split route; the rest use the checked simple
geometric gates. Counts only via census.py; geometry does not depend on Python.

**O** No independent whole-project kernel replay, no official checker.
A merged terminal across the axis range is not part of this packet.
