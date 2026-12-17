# PROJECTIVE_RECORD §4: audited radial chart and polynomial descent

Exact source: `Friedland/Workstreams/RECT-H3/2026-12-16/all-first-axes-from-25/PROJECTIVE_RECORD.md`,
Git blob `292c18ff2539a6476984906e4167914aa990cbb1`. This implements the final
paragraph of §4 abstractly, before the record-specific flattening theorem.

For a marked injection `m : H ↪ T` and target splitting `e : H ⊕ V ≃ W`,
adjoin fixed complement coordinate columns to the marked record columns.
Keep the `V`-rows of the adjugate of this square matrix. On its nonzero
determinant open this is surjective and its kernel is exactly the marked
column span. A nonzero test on the quotient pulls back to a nonzero test
multiplied by this determinant: explicitly lifting a test vector to a
record with identity frame proves nonzeroness. Thus dominance comes from
the same pre-radial records, not from an unrelated generic quotient.

`BUILD_ORDER` is the local source order. `DEPENDENCIES.tsv` gives the
exact source and transitive source-closure hashes. `preceding-differential`
and `preceding-nonlinear` refer to the immediately preceding verified
projective packets. Lean 4.33.1; for each new module:
```sh
lean -j1 -M3350 -DwarningAsError=true -o MODULE.olean MODULE.lean
leanchecker -v MODULE
```
`VERIFY.tsv` records wall time and max RSS of successful invocations.
Replay verifies these declarations against cached imports; it is not a
Left to Solve run. Only propext, Classical.choice and Quot.sound occur.

This packet does not by itself identify PROJECTIVE_RECORD's concrete
outside marks and marked products with that exact quotient, and proves
neither a whole PaperInputs field nor GridSpan or official H3.
