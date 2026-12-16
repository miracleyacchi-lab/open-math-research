## Friedland rectangular H3: b=9 with a=4 or 5
36 strictly admissible formats, in addition to the previously verified b≤8.
The checked aggregate is RectangularH3.grid_through_nine_five_rows.
Prerequisites: the complete b≤8 package and the named modules in the prior notes.
First run python3 materialize.py; python3 materialize_stage.py;
sha256sum -c SHA256SUMS. Then compile in modules.txt order under the pinned
Lean and Mathlib, -j1 -M3072 -DwarningAsError=true. The generators are
untrusted; all data is checked in Lean without native_decide.

### 6×9 extension
Additional 30 strict formats (c = 10..39), 16 quotient-certified plateau
endpoints. The newly combined theorem is grid_through_nine_six_rows.
Absolute scope: all b≤8, and b=9 with a≤6; no general H3 claim.
