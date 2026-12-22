# SharedSpine / HIGHER prerequisite checkpoints

Use original custody in `ORIGINAL-CUSTODY.tsv`; the two old archive objects are retrieved, not reverified. Match the published gzip Git blob or multipart archive SHA and then the member SHA before selecting.

Each `spine-0857-*.tar.gz` is a separately sealed `lean-batch-v1` package. Use the existing `verify_batch.py` and guarded resumption workflow. These proof objects were rebuilt from exact named original source blobs; do not interpret them as matching the original expected object SHA unless the digest is equal. Their targets remain ordinary import modules and the P38 consumer still has to pass independently.

- Batch 01 and batch 02, each of their three members: pinned Lean/Core/Mathlib/package surface only. Eigenbasis needs the pinned `Mathlib.LinearAlgebra.Eigenspace.Charpoly` cache object; digest in `Charpoly.sha256`.
- Batch 03: `HigherInitialPureCore` imports standard modules only; `HigherActualCoreExtension` imports `HigherInitialPureCore`, and `HigherActualOneBlockProducts` imports `HigherActualCoreExtension`. The generic sentence about a standard-only surface in the Batch 03 environment should be read as applying to its first member only; the other two used the same batch's accepted predecessors as recorded in `SOURCE-INPUTS-03.tsv`.
- All rebuilt proofs use one shared guard, not independent per-worker locks. The guard interval includes strict, named axiom audit and independent kernel phases; the queue dwell is separate. Do not add together simultaneous worker waits as a wall-clock measure.

The isolated P37/P38 inventories in this directory apply only to Lane 1 and the 0453 fixed baseline. For the combined next root use the coordinated P38 prerequisites inventory, not the sum of lane totals.
