# Further verified masks: 15 new cases

Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The inputs and base shape are Wave21 ArbitraryMask (13 actual cases,
SHA256SUMS digest 4734c9e21349659a5c11b9899a147efb114b1d27b62e081c1e15187f4a064ef6).
That wave's geometry is reused without alteration. It gives genuine
ordered crossed tangent rows and simultaneous receiver completion; arbitrary
binary masks and injective slot maps are checked as in that proof.

The new plans were proposed in the Wave21 search but were not accepted there.
The numeric shards in this packet certify them by reduction in the Lean
kernel. Each of the 15 public theorems in MidAllMaskDoneNext has immediate
unconditional GridSpan at the exact expected rank, applying the already
proved `AllMask.grid_rot`. Axiom audits are in the compile logs.

MidAllMaskResidualNext gives an exact list filter and proves
`GridOn prior ↔ GridOn remaining22`, relative to the explicit Wave18 200-key
input. The previous 171-key literal remainder now goes to 156; the atlas
tally becomes 26,274/26,430 relative to the earlier named union. The old
census is not a consequence of `remaining_iff22`, nor are its remaining
keys solved by this packet. This is not a full H3 proof.

Verify `sha256sum -c SHA256SUMS` and `INPUT_SHA256` in the pinned prior
flat source directory. With its checked imports on LEAN_PATH, run:

    while read -r m; do
      lake env lean -j1 -M3500 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit 1
    done < ORDER

The compiler logs record axiom checks and peak resource observations.
`BINARY_SHA256` identifies this machine's verified binaries; the hashes
do not enter any theorem. No external checker or official acceptance claim.

To regenerate in a scratch directory, provide `checked-plans.jsonl`
as `prior-plans.jsonl`, and use `next.py` with the reproduced
data compiler outputs. Alternatively `python3 emit.py checked-plans.jsonl`
regenerates the data shards and the proposed terminal module
`MidAllMaskDone.lean`; compare the latter to MidAllMaskDoneNext.lean.
Do not use payloads absent from the checked roster.
