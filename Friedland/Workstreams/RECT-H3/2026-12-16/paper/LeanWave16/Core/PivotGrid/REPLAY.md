# Critical pivot gate (Wave 16)

After the pivot packet and Wave15, compile AxisPivotBlock then
AxisPivotGrid with Lean 4.33.1 and mathlib:

    lean -M3800 -j1 -DwarningAsError=true --root=. -o N.olean N.lean
    LEAN_NUM_THREADS=1 lake env leanchecker -v N

M: AxisGraph.Pivot.strict_pivot gives the official bounded grid for
every strict format with E=L+d and L=d*q+1, d,q≥3. No integrality
of a row budget, slack hypothesis, additional bound on b, or separate
genericity hypothesis remains in this theorem. The disjointized
block takes d(q+1)+1 marks on d rows and uses a true common point
list. Assemble floor((R-c)/d) copies and a remainder of ordinary
groups, then take the actual tangent-to-grid bridge. The mark-count
bound in the local chart is automatic except at a=b=6; that corner
is covered by BinaryScope6_6 (the pre-existing exact finite atlas).
This covers the unit remainder case not available to the direct
rational chart with g≥2, even if the single-row budget fails.

C: The per-module replay is against imports, not a fresh external
replay of all dependencies. DEPENDENCIES.json records source SHA256
and recursive digest: SHA256 of the source hex digest followed in
order by research-child digest strings, each with a trailing newline.
O: the two PaperInputs as a whole are not asserted.
