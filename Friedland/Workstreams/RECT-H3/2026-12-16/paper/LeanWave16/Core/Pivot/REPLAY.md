# Real overlapping marks and disjointization (Wave 16)

In the order AxisPivotSlots, AxisPivotFan, AxisPivotRead, AxisPivotLocal,
AxisPivotPrep, AxisPivotDescent, AxisPivotSelect, compile with prior
research imports on LEAN_PATH and Lean 4.33.1 with mathlib:

    lean -M3800 -j1 -DwarningAsError=true --root=. -o N.olean N.lean
    LEAN_NUM_THREADS=1 lake env leanchecker -v N

M: For d,q≥3, 4≤a≤b, L=dq+1, q+d+1≤b, a*b=R+(L+d), b≤R,
AxisGraph.Pivot.prepared realizes at one actual point list every
overlapping fan constraint, every ordinary direct group, and every
pivot normal bound. In the chart, q common marks and d+1 coloured
private marks allow us to read d coordinates independently. The
overlapping fan is NOT a disjoint marking. AxisGraph.Pivot.descend
iterates strict finrank decrease on a moving pool and Pivot.select
produces d disjoint groups and a fresh pivot, provided d(q+1)+d≤R.
Each group has q+1 marks and a single sum relation against that
pivot, so the full block admits d(q+1)+1 marks on d rows.

C: The per-module replay is against imports, not a fresh external
replay of all dependencies. DEPENDENCIES.json records source SHA256
and recursive digest: SHA256 of the source hex digest followed in
order by research-child digest strings, each with a trailing newline.
O: these local and selection lemmas alone do not assert global H3.
