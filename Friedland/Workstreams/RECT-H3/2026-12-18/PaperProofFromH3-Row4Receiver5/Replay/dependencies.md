# Reproduction and dependencies

The preceding research commit is f5d08ef9c4c94545a58d1580781eb518798e8a7f.
Set LEAN_PATH to the unchanged earlier proof oleans and run
`python Replay/check-local.py` with their Lean toolchain. This runs strict
elaboration and independent leanchecker with one worker per module.

The paired input `PairedFirstExact153.json` (SHA256
ae0ac3b4301b2314344471891956bc5d08fa18719d1b9709a7a462250ba0ec2f)
is in `PaperProofFromH3-Row4CommonSeats/Replay/`. Its packed third-axis
assignment is in that packet's `Proof/SplitThirdSegments163.lean`.
From a clean scratch directory, use
`python generate-third.py RECEIPT SEGMENTS --receiver 5 --wave 176`
to regenerate the R5 third Lean module, exact physical label bridge
and receipt. Later receivers can use the same generator with their
own index and wave value. The Lean checks, not Python assertions,
establish the proof claims.

The frozen bank modules from receiver 2, the common joint matrix and
ready construction from receiver 3, and the common export construction
from receiver 4 are unchanged. Imports in the proof files show the
precise dependency order. No official H3 submission check is claimed.

The generator is regression-checked against earlier receivers 3 and 4
and the current receiver 5. This file-level check is not a Lean rank proof.
