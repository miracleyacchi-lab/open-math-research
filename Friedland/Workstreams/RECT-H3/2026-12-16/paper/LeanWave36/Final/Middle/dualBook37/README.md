# Executable merged atlas at the original H3 target

exact_with_atlas and atlas_keys combine check37 and both tables
through the pair of certified lookups. The printed counter uses the
same convention as Early37Book, here applied to the scaled table,
and is separate from proof. Imports Early37Book, Early37DualJoined.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early37DualBook.olean Early37DualBook.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
