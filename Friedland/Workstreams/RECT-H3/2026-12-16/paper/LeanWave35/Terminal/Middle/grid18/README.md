# A complete 18 × 20 × 26 early terminal

RectangularH3.OrbitFixed28.Five.verified_early_18_20_26 is an actual
GridSpan 18 20 26 151, assembled from 18 verified common-weight degree
conditions with 8 free prototypes, 7 fixed anchors and true tangent arms.
This uses pilot31, blocks18_1_5, blocks18_6_10, blocks18_11_17, reduced31,
MatchingCovers and Mathlib.Tactic.FinCases. The order of quantifiers is
the one in GridSpan: one grid assignment before all targets. This packet
concerns a single exact rank, not a general family or H3 completion.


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
