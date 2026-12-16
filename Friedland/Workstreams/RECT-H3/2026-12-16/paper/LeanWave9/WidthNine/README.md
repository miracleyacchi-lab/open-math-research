# Exact split quotient witness capsule

Only fixed b=9/a=9 formats proved in the compiled GridSpan wrapper are claimed.
The input witness JSON is untrusted; its derived parts and projection rows
are all checked by kernel rfl in independently compiled three-row chunks.
The chunks combine via exact checked finite-range assembly theorems.
No native_decide or additional axioms.

Use pinned Lean 4.33.1 and same Mathlib. With previous FastRows,
QuotientSound, NodalPlateau, Plateau and all transitive dependencies:
python3 materialize.py; sha256sum -c SHA256SUMS; then compile modules.txt
in its exact dependency order with -j1 -M3072 -DwarningAsError=true.
The raw companion contains the literal verified Lean files; experimental
monolithic sources are outside this package.
