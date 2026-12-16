# Common-core palette and pivot detection

After the splitgrid packet compile AxisSplitSlots then AxisSplitRead
with Lean 4.33.1 and matching mathlib:

    lean -M3800 -j1 -DwarningAsError=true --root=. -o N.olean N.lean
    LEAN_NUM_THREADS=1 lake env leanchecker -v N

M: AxisGraph.Split.slot_data gives, for q,d≥3 and m≤q,
m+d+1≤b, dq+q≤b+x+m, one physical palette with m common marks
and d+1 representatives. Every injection of q+1 real marks
containing the common m marks has the necessary slot capacity.
AxisGraph.Split.read_private proves that a Gale sum against one
pivot forces its coordinate at a private representative to vanish
if replacing this occurrence by the pivot keeps the chart tests
injective. This applies separately at each private mark of a group,
rather than only when a group has one private mark.
C: Per-module leanchecker replay against imports, not a fresh
external replay. DEPENDENCIES.json records source SHA256 and
recursive digest: SHA256 of source hex digest and research-child
digest strings in order, each with a trailing newline.
O: assembling simultaneous local witnesses and all-scale coverage
is separate; no new unconditional grid range is claimed here.
