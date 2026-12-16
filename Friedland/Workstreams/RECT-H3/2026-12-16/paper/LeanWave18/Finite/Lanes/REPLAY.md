# Wave 18 — packed inverse lane folding

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Put prior checked PackedDigit, PackedGF2 and PackedLabelsGrid imports on LEAN_PATH.
From this source directory inside the same environment, run:

```sh
sha256sum -c SHA256SUMS
export LEAN_PATH="$PWD:$LEAN_PATH" LEAN_NUM_THREADS=1
while read -r m; do
  lean -j1 -M3850 -DwarningAsError=true --root="$PWD" -o "$m.olean" "$m.lean" || exit 1
done < ORDER
leanchecker -v PackedLaneFold18 PackedLaneLabels18
```

The exact inverse solution words may be supplied together as W-bit lanes
in one word per label t, for each arm. invCheck validates each entry
against the old inverse tree. For each (q,t), selCheck validates every
coefficient bit and all padding bits. The ordinary spread times 2^W-1
gives disjoint all-one or all-zero lane masks. The selected lanes are
XOR-folded in exactly depth rounds of a shift and XOR; the low
digit is the required sum of selected words (select_eq, value_eq).
lane_grid connects the resulting product certificates back to actual
GridSpan. There are no additional algebraic hypotheses or external oracles.

Scope: generic verified certificate method; it still requires all displayed
Bool certificate checks. This reduces repeated inverse-tree lookups within
a quotient product, not the amount of work to validate all input selectors.
No end-to-end time or memory speedup is claimed without a completed
benchmark. The separate 8×32×33 terminal theorem does not rely on this method.
Local replay against existing imports passed; not an official submission.
