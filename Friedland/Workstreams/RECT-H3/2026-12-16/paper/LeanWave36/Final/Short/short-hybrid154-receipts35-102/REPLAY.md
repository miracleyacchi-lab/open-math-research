# Ordinary kernel status: (10,154,155)

These 102 of 126 explicit character proofs are local arithmetic
results. The 251-character common complex grid and the exact sub-roster
reduction are separate theorems. No complementary degree or cardinality
argument is counted here. The explicit roster, pending direct indices,
row counts, and sampled resources are recorded in PROGRESS.json.

This cumulative packet **includes**, rather than adds to, the previous
8 direct modules. The remaining modules use the same literal entries
with a cheaper syntax or an exact transposition. The final lift must
still prove that the two indexing conventions agree.

Obtain the three companion packets bound by BASE_SHA256. Use their
source regeneration steps before compiling. Check INPUT_SHA256 against
the actual project sources and SOURCE_SHA256 against the generated
directory. Use Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474
and the precompiled imports on LEAN_PATH.

    while read -r m; do lean -M1250 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < /path/to/this/ORDER

OBJECT_SHA256 binds the local objects, not a portable build. This is not
an independent replay of all imports or a result of official checking.
