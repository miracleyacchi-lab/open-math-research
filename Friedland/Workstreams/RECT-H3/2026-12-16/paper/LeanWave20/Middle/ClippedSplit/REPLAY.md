# Simultaneous overlay of two clipped masks and an auxiliary packet

Base source history: `061c3483ce3c8a62fb0d5ce2713580d251ffb826`. Lean 4.33.1,
Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Unchanged numeric test
and the four data shards are the checked Wave 19 sources, not a new search.
The Wave 19 arithmetic-only list is upgraded to actual GridSpan theorems here.

## Mathematical bridge

The namespace is `RectangularH3.Packet.SplitClip`. In a receiver, put
`k=b-s` and `e=c-s-p`. The two masked packets and the auxiliary packet
can now occupy the same third-axis slot. Each has an injective slot map;
the third map is certified by a decoded left inverse. For a slot with
unclipped demands `l,r,n`, reserve at least one place for every positive
demand, then allocate the remaining room in order. The hypothesis
`k≥3` is a sufficient condition of this local checker, not an extra
assumption on the eight terminal theorems. The costs credited in the
global count are the *clipped* demands minus their single evaluation rows.

1. `point` identifies each clipped demand with its actual cost and bounds
   its derivative quota by the available one. At fixed slot the channel
   map to `Fin 3` is injective. `load_bound` sums along that injection and
   gives total load at most `k`, without assuming all channels occur.
2. `receive` restricts the original product-row embeddings to the shorter
   quotas. Their allowed rows survive this restriction. If two selected
   labels coincide in the same slot, the sum tags agree, and the
   two masked embeddings preserve their side. Thus channel injectivity
   proves that the evaluations coincide. `Packet.overlay` handles actual
   support reservations and new filler labels, not merely an integer count.
3. `permuted` constructs a single layout on all actual labels, splitting
   each owner's labels into active and auxiliary centers. It invokes
   `Split.supply`, `Mono.rows` and five-way disjointness in this same
   layout, then applies `grid_of_placements` simultaneously at every
   receiver. `grid` decodes all four permutations and exact total mass.
   `grid_probe` also transports transposed witnesses.
4. `MidSplitClipKeys` proves the eight exact list memberships without
   axioms. `MidSplitClipCovered` proves each separate GridSpan theorem
   unconditionally and provides the disjunction eliminator
   `certified_grid`. This is not a proof of `smallLower` on its own.

## Replay

Verify `sha256sum -c SHA256SUMS`. `INPUT_SHA256` records the direct imports
in the prior flat checked module path; check these against that path. The
binary hashes identify the local object files, not a requirement for other
platforms. With the matching prior objects and this directory on LEAN_PATH,
and Mathlib's Lake environment available, compile one module at a time:

    while read -r m; do
      lake env lean -j1 -M3500 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit 1
    done < ORDER

Empty Lean log means silent success. The ordinary build checks proof terms
with the Lean kernel; the public theorem logs print the exact axiom sets.
The search code, replay script, coverage totals, and SHA tools are not
part of the logical proof.

In a scratch copy, run `python3 coverage.py > tally` and compare `tally`
with `coverage.log` and the two generated sources with the originals.
This checks exact set subtraction on the previous 200-key list, not the
exhaustiveness of all earlier lists. The new 192-key list is relative
to that named union and excludes no independent Wave 20 results.
No overall H3, independent external checker, or official acceptance claim.
