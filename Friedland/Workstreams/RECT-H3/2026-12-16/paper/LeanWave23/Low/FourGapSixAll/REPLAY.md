# Four-row fourth long gap: c=b+6

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The prior chart, ManyGap, OffsetTwo, and Wave21/Wave22 packets must be
available on LEAN_PATH. DEPENDENCIES.json pins the previous modules'
source hashes and ordered import closures. Use the new ORDER in a clean
directory with the prior import closures available.

```sh
set -eu
sha256sum -c SHA256SUMS
export LEAN_PATH="$PWD:$LEAN_PATH" LEAN_NUM_THREADS=1
while IFS= read -r m; do
  lean -j1 -M3850 -DwarningAsError=true --root="$PWD" -o "$m.olean" "$m.lean"
done < ORDER
```

For b≥13, the critical rank is (2b+4). Residues 0,1,2 modulo 6 use the
previous exact tail-size constructions, now with four independent
colours. Residues 3,4,5 use the same proved augmented Cauchy chart, with
every marked colour and sender verified by the finite label allocation.
Ordinary receivers send to other colours; fixed-slot receivers use old
reserved labels and injective coloured tail donors. These are charts
valid for every n with b=6n+s≥13, not rank extrapolations from samples.
The genuine tangent/grid connection is the existing shifted- and
unshifted-label chart, not an abstract budget inference.

For c=b+6, the fully checked terminal is fourth_gap_all: every b with
Strict 4 b (b+6) has GridSpan at its expected rank. No b is excluded in
this strip. The existing small instances with 5≤b≤9 were reused. At
b=10,11,12, three certified ternary right inverses have been checked in
Lean; their ranks are 23,25,27 respectively. The generation script and
witness JSON are untrusted input; the compiler checked the actual
matrix identities used by the existing ternary-to-integer-grid bridge.

Any included leanchecker log replays new declarations against imports.
It is not a fresh replay of the full dependency closure or an official
Left to Solve receipt. The entire rectangular H3 statement is outside
the scope of this packet.
