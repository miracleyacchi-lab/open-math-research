# A16 remainder after removing the older fleet proofs

This packet certifies 1,148 exact rank-plateau keys and 4,348 strict
formats in the bounded a=16 part of the previously specified upper
wing. Earlier five chart batches, A13/A14 fee witnesses, A15
certificates and the three separate Plateaus42 keys were counted in
the old ledger, not again here. The original A16 draft had 1,180
candidate keys; we discarded 32 (93 triples) already covered by
previously checked Fleet proofs. No retained key overlaps one of the
44 earlier partial Fleet intervals.

Lean verifies all chart predicates for the unchanged selected payloads
with kernel reduction. The checked terminal is the literal integer-grid
witness at the original expected rank. The quantifier on the target
tensor is unchanged. In particular boolean selection of a chart
does not assert that an unchecked numeric condition proves H3.
Only the current bounded data set is certified.

With Lean 4.33.1 and pinned mathlib
0df444a360eaa60ab8c11dca51a86af692955474:

    sha256sum -c --quiet SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. \
      -o Early48BatchA16Novel54.olean Early48BatchA16Novel54.lean

Retain the original direct imports and their dependency hashes.
This packet is an ordinary compiler pass with printed axiom audit.
No full graph replay or official submission is implied.

The accompanying C bookkeeping checks both older exact manifests,
the prior overlap with Fleet, all decoded keys and
SHA256 receipts. It counts instances
with known witnesses in this gate union; it does not prove additional
geometry or give a global unresolved-count estimate.
