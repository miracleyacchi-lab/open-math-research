# Seven and eight rows: all admissible rectangular H3 dimensions

**M+C.** For every integer `a∈{7,8}`, `a≤b<c<(a−1)(b−1)`, the actual critical tangent sum spans the complex ambient space and the official bounded integer-grid witness exists. Thus `grank(a,b,c)=ceil(abc/(a+b+c−2))`. The adjacent boundary `c=(a−1)(b−1)` follows separately from the archived upper-boundary proof.

Let `L=a+b−2`, `R=ceil(abc/(L+c))`, `E=ab−R`, and `t=c−L`. The archived short, diagonal and width-free second-width results cover `c≤L` or `E≤2b`. For the rest use the following exhaustive partition.

1. **`b≤77`:** [BAND](BAND.md) proves a general sparse elimination lemma preserving the full actual conormal kernel. The exact certificates verify 9,054 maximal third-axis dimensions, which project to 11,410 strict triples without changing R. Three literal uncompressed rank comparisons check the window convention for all three relations of `E−L` to `L`.
2. **`78≤b<600`:** [SEVEN_EIGHT §5](SEVEN_EIGHT.md#5-exact-overlap-and-finite-ledger) bounds the uncovered t by b using [FIVECORE](FIVECORE.md) for `a=7,E≤(4−√2)b` and the archived eight-row theorem for `E≤3b`. Sufficient scalar gates cover the finite complement except 36 seven-row cases. [EXTRA](EXTRA.md) certifies all 36 literal systems; the list and critical ranks are reconciled by [check-extra.py](check-extra.py).
3. **`b≥600`:** [SEVEN_EIGHT §§1–3](SEVEN_EIGHT.md) proves `1≤t≤3b/4` using genuine allocations, local minors and simultaneous target completion. Its §5 proves the exact overlap for `t>3b/4` with FIVECORE or the archived eight-row theorem.

Each geometric or exact finite branch proves that a maximal literal tangent minor is nonzero. Its integer coefficients and degree at most 2abc give a witness on the bounded integer grid by iterated interpolation. Standard dimension counting proves the generic-rank lower bound.

Separately, [SEVEN_EIGHT §4](SEVEN_EIGHT.md#4-uniform-small-axis-addendum) and [LINEAR_NEAR](LINEAR_NEAR.md) prove the lower-gap interval `1≤t≤b/3` whenever `7≤a≤24,b≥1000a`, `25≤a≤99,b≥400a`, or `a≥100,b≥100a`. These addenda alone do not claim all t or all a.

## Outer width across all a≥7

Combine the low-gap result above with [LINEAR_MIXED](LINEAR_MIXED.md) for `t≥b/3` at the same width thresholds (including equality in both when integral). [MIXED_GROWTH](MIXED_GROWTH.md) is the uniform averaged product-code argument with moving cuts; the replay verifies exact scalar interval margins, not randomly sampled tangent ranks. Thus for all admissible c the result holds whenever `b≥1000a` for `7≤a≤24`, `b≥400a` for `25≤a≤99`, or `b≥100a` for `a≥100`. Use the archived cases separately for `c≤L` and for the inclusive upper boundary. The previously proved all-width `a≥1000` result then gives the stricter coarse enclosure `b<99,900` for any surviving strict case (`a=7,8` are already closed here).
