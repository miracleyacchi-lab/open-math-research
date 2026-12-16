# Rectangular H3 exact b=9 witnesses
This compact slice adds only the theorem scope stated by its Lean names.
No unchecked slices or unresolved universal H3 theorem are claimed.

Prerequisites: the previous fully verified width ≤8 and width-9 a≤6
packages and all Wave5 quotient soundness modules; use pinned Lean 4.33.1
and Mathlib. Run python3 materialize.py then sha256sum -c SHA256SUMS and
compile modules.txt in order with -j1 -M3072 -DwarningAsError=true.
Point JSON is the only certificate input; generated data is not trusted
until kernel-checking, and no native_decide is used.
