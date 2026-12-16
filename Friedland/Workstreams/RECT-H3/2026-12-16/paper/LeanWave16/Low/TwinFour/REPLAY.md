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

M/Lean. For a group assignment g : P -> Fin 2, retain the ordinary
middle labels and split the spare label into two negatives of sums over
the two groups. Voices and slopes agree on the two spares. Restricting
to one spare at a time gives genuine velocity rows with an injective
slope parameter (A4TwinLabels); mask the middle labels outside that
group only when extracting its velocity. Each G receiver slot requires
a separately witnessed open set for the combined direct and both
masked velocity tests (A4TwinMark/G). In the H pivot, by contrast,
retain *all* ordinary middle labels and use the spanning property to
annihilate both spare third vectors without ever assuming the two
spare slopes are distinct (A4TwinH). A four-slot third frame and the
transport of an annihilator proof to a literal integer grid are
checked in A4TwinFrame and A4TwinTransport.

The chart gluing is checked in A4TwinChart.
The conditional grid reduction is checked in A4TwinGrid.
The unconditional multiple-of-four case is checked in A4TwinExact.
O. The full firstAxes field and the full H3 theorem are not claimed.
