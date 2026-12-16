# Additional source recovery check (not a Lean check)

Applies strictly to the companion sixth53freeze packet with SHA256 of
SHA256SUMS = b45854cd9856a8ca9b05ee2971d9ea535223f6ae7dcde13fbc1aef884df5ac12.
For the 581 base sources and all 85 archive pieces we assembled a
local mirror of just the referenced checkout files, using working copies
at their Git paths. The selected Git IDs were taken from the pinned tree
98bcf2e624747418074a81e8ec6bb9d6e604ff41, not a moving branch.
The frozen restore.py rejected any mismatched base blob or archive part,
read the literal archive members and validated SHA256 for the 967 outputs.
A second sha256sum -c SOURCE_SHA256 pass also succeeded. This test used
CPython 3.13's built-in SHA implementations to fit a 32 MiB virtual-memory
test cap; the SHA results were confirmed independently by sha256sum.
No source text from an archive was executed. No full clone, Lean build,
fresh kernel replay, or official checker run is implied by this note.

For normal verification run the instructions in sixth53freeze/README.md.
For a lower-memory cross-check of just the two older Generated archives
at the pinned revision, set base to its Friedland/LeanArchive/2026-12-16
folder, then execute in this packet directory:

    set -o pipefail
    cat "$base"/Generated/lean-src.part-* | xz -dc --memlimit=8MiB | python3 -ISB checkgen.py stage-final
    cat "$base"/Continuation/Generated/lean-src.part-* | xz -dc --memlimit=8MiB | python3 -ISB checkgen.py delta-final

The separate streaming check matched 173 source hashes (32,898,519
bytes) plus 1 (365,001 bytes). The companion frozen packet was not changed.
