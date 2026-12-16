# Completing the early atlas registry (delta from early21plus)

This packet requires the existing early21plus archive, checksum-table digest
b00ed1ec8c60a1b6d27495ba34ff188c72c68f3c54e4476e18b4cc47c5643ec3.
Import its 13–21 registries, Early29Index and Early30Core; do not replace
any checked source. Three new registries cover rows 22, 23 and 24. The
complete_registry theorem in RectangularH3.Middle29.Early concludes, for
each 13 ≤ a ≤ 24, Covered a (collect outstanding). The list has 59
distinct triples verified by Lean. The entries not in it are routed
through a typed split or one of the fast tests; this packet does not
establish GridSpan for any of the 59. The geometric pointwise bridge
point_or_list is included in early21plus.

By independent root counting the full early wing has 11,296 triples,
2,223 fast and 9,014 routed, leaving 59 keys before considering separate
orbit certificates. The Lean registry, not this tally, proves coverage.
For an independent inventory, unpack both Lean.tar.xz files into the
same clean directory and run join_counts.py with its path as argument.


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
