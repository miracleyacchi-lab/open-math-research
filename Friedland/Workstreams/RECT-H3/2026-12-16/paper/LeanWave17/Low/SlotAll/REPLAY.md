# Two middle relations in the second long gap, four rows

Source compatibility: Lean v4.33.1, mathlib and verified prior waves.
From this directory with dependencies on the module path:

```sh
sha256sum -c SHA256SUMS
export LEAN_PATH="$PWD:$LEAN_PATH"
while read -r m; do
  lean -DwarningAsError=true -j1 -M3850 --root="$PWD" -o "$m.olean" "$m.lean" || exit 1
done < ORDER
```

Use ORDER for the checked module list. Each closure digest combines the
file's source hash with the hashes of its dependencies in import order;
mathlib and core use the pinned toolchain. The logs record elaboration,
kernel checking and selected axiom reports, not independent checker replay.

Requires the Wave16 TwinFour baseline without edits.

M/Lean. The slot family admits each spare as a receiver, with its own
direct, weighted and masked transfer rows, all derived from actual
annihilating tangent equations. The four balanced cores can be extended
by two zero-voice rows. These rows kill the two remaining variables at
two marks directly, and the other two marks through the corresponding
spares. Together with the previously verified multiple-of-four case,
this gives second_gap_even: GridSpan 4 b (b+4) (expected 4 b (b+4)) for
every even b at least 4.
The 3 modulo 4 case is checked by A4TrimExact.

The remaining 1 modulo 4 case is closed by A4MixedExact. Here one new
ordinary label has its third mark equal to a sum of two basis marks.
A4MixedMark requires joint injectivity for both components on a slice.
A4MixedLeft tests the mixed label and the tilted direct row together,
whereas A4MixedRight uses the two masked spare sums with opposite
assignments. The only Cauchy tests use genuine, separated donor and
receiver slopes. Choosing a common generic middle/voice point is done
by the polynomial open intersection, not by assuming either specialized
witness satisfies the other test.

Unconditional result:
RectangularH3.OneSided.Twin.Mixed.second_gap_all (b : ℕ) (hb : 4 ≤ b) :
  GridSpan 4 b (b+4) (expected 4 b (b+4)).
The critical rank is 2b+2, by the earlier A4TwinExact.

The small dispatch A4MixedCover combines this with the checked c ≤ b+2
and c = b+3 theorems. Its four_initial and four_initial_span cover every
Strict 4 b c with c ≤ b+4. No assertion about c > b+4 is made here.
O. The full firstAxes field and the full H3 theorem are not claimed.
