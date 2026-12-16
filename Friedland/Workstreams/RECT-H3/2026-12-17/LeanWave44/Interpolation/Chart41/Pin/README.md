# Candidate local source closure for PairFamilyChart39

177 nonstandard source modules, ordered with every directly parsed import
before its importer. EXTERNAL records the imported library boundary; ordinary
Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 are required.
This list is for a clean replay and is not an independent kernel result.

If different versions of a source have been retained, the source next to
the first live compiled object on the working module path was selected.
For the 1 objects with no adjacent source, the exact same object bytes
were required alongside another source; DUPLICATES.json pins the object hashes.
2 earlier source-only names with differing contents are listed in
SHADOWED.json, using SHA256 instead of private machine paths. SOURCE_SHA256
refers to the selected flat-tree copies; EDGES.tsv is importer then import.
A source/object pairing alone cannot establish the history of a compiled
object. Rebuild from the selected sources and run the independent checker
before relying on complete dependency verification.

Use a clean directory containing these flat .lean sources, without any
historical local objects on LEAN_PATH. To recover this source tree from
an extracted archive of the matching proofs, run `python3 collect.py /path/to/extracted --out /new/tree`. It never runs retrieved files.
Compare against this manifest, then
build in ORDER. Keep the fresh output directory on LEAN_PATH for later rows.

    sha256sum -c /path/to/manifest/SOURCE_SHA256
    while read -r m; do lean -j1 -M3650 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < /path/to/manifest/ORDER

The ordinary local acceptance at this root is recorded in INPUT_SHA256's
companion packet. No official acceptance is claimed here.
