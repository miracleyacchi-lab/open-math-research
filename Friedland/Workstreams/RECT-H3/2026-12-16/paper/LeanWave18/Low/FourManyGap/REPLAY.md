# Wave 18
Lean v4.33.1. Requires the checked Wave16 TwinFour and PackedLabels
prerequisites. Place prerequisites in LEAN_PATH. Source digests and ordered
transitive hashes are in DEPENDENCIES.json.
```sh
sha256sum -c SHA256SUMS
export LEAN_PATH="$PWD:$LEAN_PATH"
while read -r m; do
  cap=3400; case "$m" in A4Many*) cap=3850;; esac
  lean -DwarningAsError=true -j1 -M"$cap" --root="$PWD" -o "$m.olean" "$m.lean" || exit 1
done < ORDER
```

M/Lean: RectangularH3.OneSided.Many.long_gap. For b>=4, m>0,
m+2 dividing b, m(m+4)<2b+m+4, the actual integer-grid GridSpan
holds at 4,b,b+m+2 and expected rank 2b+m. The quadratic gate is
equivalent to criticality at 2b+m, proved as long_rank_iff. This
extends the two-mask construction to unbounded gap via m cyclic
masks. carry, donor_group, donor_injective and donor_ne construct
replacement donors for any missing receiver bucket. The ordinary
pair and masked Cauchy rows are proved from honest tangent equations,
not assumed. The chart uses simultaneous opens and an H witness in
both parities. No independent checker replay or all-b claim.
