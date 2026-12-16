# Wave 15: projective companion

kernel.log records successful **leanchecker replay from imports** for all
13 modules in the main Projective BUILD_ORDER, in the same Lean 4.33.1
toolchain. Reproduce from mathlib with the olean directories of those
modules and ContactOpen on LEAN_PATH:

    LEAN_NUM_THREADS=1 lake env leanchecker -v $(cat "$D/BUILD_ORDER")

This is replay by Lean's own checker, not an independent implementation,
not --fresh, and not official acceptance.

ProjectiveWindow.lean is a separate checked auxiliary module importing Target.
It proves the exact floor constraints on entering PROJECTIVE_COVER for
25≤a≤47, 4a≤b, c>L+b and E>3b. It is not a covering or a grid proof.
Compile with the Target dependency directory on LEAN_PATH:

    lake env lean -M3800 -j1 -DwarningAsError=true --root="$D" \
      -o "$D/ProjectiveWindow.olean" "$D/ProjectiveWindow.lean"

The compile log records the axiom audit. The separate module is not
one of the thirteen modules in kernel.log.
