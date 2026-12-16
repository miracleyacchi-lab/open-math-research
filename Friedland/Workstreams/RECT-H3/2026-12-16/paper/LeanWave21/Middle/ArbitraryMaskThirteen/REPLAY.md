# Arbitrary pure packet masks

Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
This is an actual tangent construction extending the interval-coloured
core plan to any binary mask and separate injective label-slot maps.
It uses the full donor kernel and does not claim the tail-combination
construction of SPLIT_LADDER.

For each evaluation (v), its first (d) other labels have natural indices
(j=k) if (k<v), and (j=k+1) otherwise. They give genuine
pure product rows, of colour at index `min k v`, by the checked
`Mask.chosen_row`. Restrict that selection to the requested mask colour.
`MidAllMaskSupply.supply` (namespace `RectangularH3.Packet.AllMask`)
obtains exactly the counted derivatives plus one ordinary row,
with injective middle labels, and no unsupported hybrid tail rows.

At one receiver, the two slot maps have checked inverse indices.
`receive` checks actual slot loads and never identifies two evaluations
of the same support within a slot. The ordinary labels of the two
packets are reserved once per slot, and `Packet.overlay` fills capacity
only by actual new exterior ordinary rows. `permuted` constructs each
receiver in the same owner/destination/colour layout, then invokes
`grid_of_placements`; `grid_rot` decodes the balanced cyclic label
counts at the expected rank, including exact mass and all disjointness.

Each listed triple has an unconditional `GridSpan` theorem, not merely
positive arithmetic. The candidate search is unnecessary for replay.
The Lean data shards directly contain the integer plans, and all
reflection uses the Lean kernel. `remaining_iff` sets aside these 13
keys from the prior explicit Wave18 lower roster, after the previous
Wave20 reduction, 184 → 171. To be precise it is an equivalence
of the initial **200-key** `GridOn prior` obligation and the new literal
`GridOn remaining`. It neither proves the residual nor the exhaustiveness
of that original ledger list. Combining with the previous named census
gives 26,259/26,430; not the full middle or H3 theorem.

Verify `sha256sum -c SHA256SUMS`. With the pinned prior compiled imports
and this directory on LEAN_PATH, compile serially in ORDER:

    while read -r m; do
      lake env lean -j1 -M3500 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit 1
    done < ORDER

`INPUT_SHA256` fixes the direct import sources. `BINARY_SHA256` identifies
the verified local binaries. The successful Lean run logs record the
axiom audits. If included, `audit-*.log` records a Lean kernel replay
against imports and is not an official or external checker. Do not infer
kernel replay of modules absent from those supplementary logs.

In a scratch copy, run `python3 emit.py checked-plans.jsonl` and
`python3 roster.py MidAllMaskDone.lean > census`. The generated Lean files,
residual text `after`, and the count in `census` match this packet. The
Python scripts are reproducibility aids and not part of the trust base.
