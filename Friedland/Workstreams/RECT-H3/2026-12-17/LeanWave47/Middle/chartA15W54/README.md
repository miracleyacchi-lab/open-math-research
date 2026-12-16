# Narrow-rectangle A15 exact chart certificates

The 1,229 verified records are pressurized chart configurations
with simultaneous seats, owner labels and exact prices. They give
literal bounded integer grids at the specified critical rank, and
project only within the same rank plateau. The corresponding 4,270
strict triples count only the relative wing47 list, before overlapping
other coverage proofs. The earlier 2,644 A13/A14 records plus these
1,229 records have disjoint keys. The separate PairPlateaus42 keys
are also disjoint from this batch.

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The terminal result is an ordinary Lean check and printed axiom
audit, not full independent dependency verification or submission.

    sha256sum -c --quiet SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early48BatchA15G00.olean Early48BatchA15G00.lean

The raw packed Nat data are untrusted; only their checked predicates
enter Lean. This neither proves smallDeficit globally nor closes the
remaining A15 widths. Use count.py with the older reports and every
individual hash-pinned packet to reproduce the selected-key count.
