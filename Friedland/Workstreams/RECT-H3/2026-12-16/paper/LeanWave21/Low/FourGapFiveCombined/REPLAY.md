# First-axis four: third long gap

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Compile the existing chart, ManyGap and OffsetTwo files (and earlier finite
witnesses when applicable) first; their exact source hashes and import DAG
are in DEPENDENCIES.json. The new ORDER can be compiled from this directory:

```sh
set -eu
sha256sum -c SHA256SUMS
export LEAN_PATH="$PWD:$LEAN_PATH" LEAN_NUM_THREADS=1
while IFS= read -r m; do
  lean -DwarningAsError=true -j1 -M3850 --root="$PWD" -o "$m.olean" "$m.lean"
done < ORDER
```

The core chart uses one ordinary receiver per core row and donor per
colour. Each extra tail-transfer coordinate comes with a tail donor and
an extra receiver slope; within its marked colour the honest third row
extends the old n×n Cauchy system to (n+1)×(n+1). Donors and receivers
stay distinct; untouched colours retain the exact smaller system.
After those Cauchy systems the two remaining coordinates are killed by
the pair of genuine first- and second-arm equations at the same label,
including at a dependent label when marked. Per-slot test opens and the
H requirements are intersected by the existing actual tangent chart.
No local-to-global rank assertion is assumed. The binary checks certify
actual tangent right inverses independently of the ignored search process.

The final checked theorem is third_gap_new_scope. For any Strict 4 b (b+5),
it proves GridSpan at the expected rank under b modulo 5 ≠ 1 or b=6.
The two new infinite residue classes are 3 and 4 modulo 5. The newly supplied
binary seeds 4×8×13 and 4×9×14 close the small thresholds in those classes.
For 0 and 2 the proof reuses the earlier divisibility and offset-two theorems.
The re-used finite instances of widths 5,6,7 do not count as new data.
The remaining residue b≡1 (mod 5), b≥11, is not established by this packet.

All Lean compilation logs support only the modules listed here. Any local
replay logs are from leanchecker against imports, not a fresh audit of the
entire theorem closure or official challenge acceptance.
