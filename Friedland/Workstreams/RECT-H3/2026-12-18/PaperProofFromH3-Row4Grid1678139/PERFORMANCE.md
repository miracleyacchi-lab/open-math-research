# Verification cost and the next experiment

Strict Lean and an independent kernel run are separate measurements
in TIMING.json, not the total time needed to find or write proofs.
The same raw-input tables are reused by both checks.

The bank-only optimization changes the unit of validation from
a dependent label-index property checked separately at each coordinate
to one exact list equality per bank seat, with a generic Lean
implication recovering the original dependent property. The unit-only
optimization changes pointwise list indexing to one row equality.
The optimized wrappers do not alter the receiver proposition, raw seat
order, roster, or final geometric theorem.

A five-sample-per-arm alternating Init-only microbenchmark compared
the original and bulk bank arithmetic at the same terminal receipt:
median strict 3.030 vs 2.759 seconds, median independent kernel 1.429
vs 1.148 seconds. The sum of those episode medians is roughly 12.4%
lower, but this neither measures the whole receiver nor predicts
the checker cost at another shape. Keep the checked baseline.

Measure larger inputs after this case on the same guarded computer:
(A24,B82,C201) R1 stresses ordered slot count and (A23,B94,C213)
R1 stresses masked columns. To compare baseline with the new route,
use identical data and constraints, alternate the order, check both
with the independent kernel and record max RSS with times. Do not
multiply one-format timings into an estimate for all H3 or count
untested drafts as verified.

For the full-package replay, take the exact archived baseline module.
Apply `Draft/BulkBank/patch_pilot.py BASELINE TEMP` and then
`Replay/optimize_unit.py TEMP OPTIMIZED`. Include the new
`PairedCatalogBankBulk189` module on OPTIMIZED's import path, compiling
and independently checking it first. These separate source copies have
the same namespace and must not be imported together.
