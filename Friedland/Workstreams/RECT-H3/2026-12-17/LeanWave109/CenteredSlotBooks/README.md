# CENTERED: from finite slot books to the actual grid

Bank.grid_of_slot_books, CenteredConstruct132.lean: Given the original
physical owner rosters, successor assignment, packet shape, and one
slot book per receiver, the critical-rank GridSpan follows for the
specified rank r. The finite book's obligations are distinct anchors at
each slot, coherence of all counts at a mixed evaluation, exact color
assignment, one slot per shared evaluation, and the filled total of each
slot. No raw or projected rank assumption is required. Dimensions,
stencils, bit colors and the row descriptors remain untrusted inputs.
The proof constructs both the charge catalog and a finite reverse-order
plan, then leans on grid_of_finite_plans from the preceding release.

This is the general geometric conversion of the paper's tabular
certificates; it is not a Lean check of the 28,335 files nor of
PaperInputs.centered. The module does not say that numeric slot
books always exist. Finding/verifying those books is separate.

Replay under the pinned 107 toolchain and modules, setting H3ROOT,
H3BASE and H3CENTERED as for the previous release (include verified 107,
127, and 128 objects in the latter flat search path, or put 127/128 in
local obj/). Check SHA256SUMS then run run.sh with, in order,
CenteredRoster129, CenteredBook130, CenteredReplay131 and
CenteredConstruct132. The individual timestamps and RSS are in logs.
Every endpoint's printed axioms are only propext, Classical.choice and
Quot.sound.
