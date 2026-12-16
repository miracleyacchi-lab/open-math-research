# Rectangular H3, Wave23, cropped masked packets

Input is the frozen middle-lower roster from Wave22 (published input commit
`e955d67edd514a8915cc89b6e0694d4e329201ec`). Its byte hash is
`ed3e9ed88485cb49e796a28261dc641be0d84d6f7d2ed035ac8f7fbf1ec8ebdb`. The old 200-key atlas is used only through the
prior theorem `remaining_iff_clip22`. No other lower or H3 hyp is discharged.

The proof preserves actual crossed rows, not merely counts. For a chosen
colour absent before offset o, a selected companion has
`min(core index, evaluation index) ≥ o`, hence both endpoints live in
the restricted donor suffix. Only these retained evaluations reserve
ordinary rows. Overlapping packet slots keep at least one actual row
for each nonempty support, and clipped reserves account for fresh fillers.
The same Layout fixes owner, destination, colour, and level for all slices;
the checked global permutations are part of the witness. Owner masses
need not be balanced. The finite selected list is 21 genuinely new
unconditional expected-rank `GridSpan` lemmas; `remaining23` contains
exactly 129 keys, with no new claim outside this atlas.

Dependencies: Lean 4.33.1, mathlib SHA
`0df444a360eaa60ab8c11dca51a86af692955474`; frozen prior modules are
identified by `INPUT_SHA256`. Put those imports on `LEAN_PATH` and the
packet directory as the first new module path. Compile in `ORDER` with
`lean -j1 -M3500 -DwarningAsError=true --root=. -o NAME.olean NAME.lean`;
all concrete Data leaves here were checked with `-M1400`. Hashes of
the exact compiled outputs are in `BINARY_SHA256` (Lean binary,
source paths/source attachment options, and compiler imports can affect
byte reproducibility). Recheck the two terminal declarations with
`LEAN_NUM_THREADS=1 leanchecker -v MidCropDone MidCropResidual` or
separately under shorter per-command caps. Replay status: independent terminal replay pending at this freeze.

`python3 emit.py checked-plans.jsonl` regenerates all Data sources;
`split-keys` controls which proofs are divided into groups of at
most three owners. With degree and slot maps unchanged, the
`19_64_147` monolithic test exceeded the kernel's memory cap at
`-M1400`; its split leaf passed in 9.76 s with peak RSS 1246908 KiB.
This is a local proof-build measurement, not a claim about the official
checker. No reflection uses `native_decide` or trusts the untrusted plans.
The Python emit/replay script generates terms, never establishes their truth.
`python3 finish.py checked-plans.jsonl` also regenerates both terminal
sources and the exact remainder after the Data .olean files and compiler
logs are in place. `#print axioms` receipts in the compiler logs are
standard axioms only. This is not official Left to Solve acceptance.
