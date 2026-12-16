# Four-row, offset two: generic m+2 receiver slots

M/Lean: `RectangularH3.OneSided.Many.Offset.long_gap_offset_two`.
For b ≥ 4, m > 0, (m+2) dividing b−2 and m(m+4)<2b+m+4,
the theorem proves literal GridSpan 4 b (b+m+2) at the expected rank.
There is no parity assumption. In particular `third_gap_two` gives the
case c=b+5 for all b≥8 with b mod 5 = 2. The inequality is exactly
the condition for the expected rank to equal 2b+m, by the earlier
`long_rank_iff`. No other congruence classes are claimed here.

Extend the checked m-mask core of width (m+2)n by two coordinates.
Two slots receive an ordinary tail label each, while the other m use
one dependent label per colour. For each dependent slot j the unused
coordinate has packed index m⌊n/m⌋+(j−1 mod m). Its presence as a
replacement donor would require row m⌊n/m⌋+m−1, outside the allowed
rows. Thus the active extension label is not a donor or receiver. The
core Cauchy equations survive the extension exactly; the extra pair is
detected by two honest rows with distinct slopes. All slot tests and
the H test are intersected on one common open before transporting
the actual tangent witness to the integer grid.

Use Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474
and the checked Wave18 ManyGap modules and all their prerequisites.
The recursive source hashes in DEPENDENCIES.json use the same ordered
dependency convention as ManyGap. Run from this folder:

```sh
sha256sum -c SHA256SUMS
export LEAN_PATH="$PWD:$LEAN_PATH"
while read -r m; do
  lean -DwarningAsError=true -j1 -M3700 --root="$PWD" -o "$m.olean" "$m.lean" || exit 1
done < ORDER
```

The logs contain standard axiom audits for the exported results.
No independent replay of the full closure or official checker pass is asserted.
