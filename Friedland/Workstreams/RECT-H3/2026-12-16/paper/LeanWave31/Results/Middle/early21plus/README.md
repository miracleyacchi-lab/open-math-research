# Early strip split certificates: first axes 13–21

In namespace RectangularH3.Middle29.Early, theorem coveredA for each
A from 13 to 21 certifies every key in rowKeys A as either a typed
SplitBatch27.Routed witness or a member of the displayed list restA.
The lists range over A ≤ b ≤ 64 and b < c ≤ A+b+2, after excluding
the three simple tests and the three orientations of the pencil test.
All dimensions are strict. Keys use A + 32 b + 4096 c; the actual
recoverability proof uses both bounds, not arbitrary Nat injectivity.

Each numeric instruction string elaborates to constructors of the
inductive split calculus. The tactic is not a trusted oracle. Roots
are checked with a typed Batch; the arithmetic and coverage equations
are checked by the kernel. Search did not establish the residual cases.

The generic short_row theorem imports the geometric bridge and proves
ShortEnds A b from a checked registry and grid witnesses for its literal
remainder. The argument first removes the pencil tests, then decodes each
routed key using A < 32 and b < 128.


## Replay and scope

Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Provide the compiled imports listed in EXTERNAL, with their transitive
dependencies, on LEAN_PATH. Check against DIRECT_SOURCE_SHA256 and the
corresponding earlier receipts. DIRECT_OBJECT_SHA256 records the observed
build, not an assumption that object bytes reproduce across toolchains.
Use an otherwise empty directory for the unpacked files.

    sha256sum -c SHA256SUMS
    mkdir -p replay
    tar xJf Lean.tar.xz -C replay
    cd replay
    sha256sum -c ../SOURCE_SHA256
    sha256sum -c ../LOG_SHA256
    export LEAN_PATH="$PWD:$LEAN_PATH"
    while IFS= read -r m; do
        lean -M4600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit 1
    done < ../ORDER

Each archived log is an elaboration/kernel check with the indicated imports
and #print axioms for the listed declarations. No claim of a fresh independent
transitive kernel replay or of acceptance by the official checker is made.

While still in replay/, `python3 ../join_counts.py .` independently checks
the dimension counts and root lists. Its output is bookkeeping only;
the Lean proofs, not the Python output, establish the implications.
