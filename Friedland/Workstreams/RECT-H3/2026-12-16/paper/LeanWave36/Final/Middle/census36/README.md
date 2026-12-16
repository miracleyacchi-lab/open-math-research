# Exact filtered list of small-deficit upper endpoints

Middle36.Census.entry, reduced_iff and all_ends are mathematical
equivalences to the old deficit-end predicate. For each a,b, rest
enumerates precisely those d with the stated bounds and rank, no
prior simple/wide exit, and a false result of the new executable
scanner. No per-triple geometric proof of the resulting keys is
claimed. The #eval census is computational only. Lengths count
the whole predecessor intervals associated with a surviving endpoint;
some individual predecessors may have their own independent exit.
Depends on Early35Run.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early36Census.olean Early36Census.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
