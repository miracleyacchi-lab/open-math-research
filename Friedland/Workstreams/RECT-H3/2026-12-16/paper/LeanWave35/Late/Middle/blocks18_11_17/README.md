# 18 × 20 × 26: mixed-anchor inverse blocks 11 through 17

This packet depends on the existing pilot31 (degree zero and literal
layout) and reduced31 packets. In RectangularH3.OrbitFixed28.Five it
provides D18_20_26hN_ok for N = 11…17. Each proof checks the full
520-row character block by kernel reduction, all three arms of each
of the 8 free prototypes and 7 fixed anchors included. No equality of
the seeds between degrees is needed. The weight layout is shared.

These are individual accepted inverse checks. Only a subsequent
terminal using all 18 degrees can claim GridSpan 18 20 26 151.
This partial data does not remove any pending31 entry.

Regeneration using the previously published pilot31/early31_five.py
and unpacked early59C seeds, from a separate scratch directory:

    f=$(echo ../early59C/seeds/18-20-26-*.in)
    python3 ../pilot31/early31_five.py "$f" "${f%.in}.log" 11 18

The generator also writes a draft join. Do not count or compile
that draft before all its dependencies are verified.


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
