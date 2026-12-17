# HIGHER fixed-flag shared-cell fibre and the remaining generic-defect interface

The exact paper sources, scope, and remaining assumptions are listed in
AUDIT.md. The two new Lean modules reuse the preceding verified actual
common tangent readout. The first identifies actual primary owners and
counts each retained cell once. The second proves surjectivity of the
combined tests from fixed annihilator planes, the exact kernel dimension,
and containment of the actual fixed-flag incidence in that kernel.
This is the proved large-branch fixed-flag charge k(L-k+1)g. It is not
a count for the whole varying-defect-flag family, and proves no GridSpan.

DEPENDENCIES.tsv supplies local source SHA256 and source-closure SHA256.
preceding-* denote unchanged prior Wave107–108 dependency packets.
Recheck these new modules in BUILD_ORDER over those pinned imports with
Lean 4.33.1:
    lean -j1 -M3350 -DwarningAsError=true -o MODULE.olean MODULE.lean
    leanchecker -v MODULE
VERIFY.tsv records the successful strict compilation and kernel replay
against cached imports; this is not the official Left to Solve check.
The new audited declarations use only propext, Classical.choice,
and Quot.sound.
