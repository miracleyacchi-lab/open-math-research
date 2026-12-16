# Executable ribbon table merged at the target

exact_with_ribbons and key_filter add the certified 1,356-row
table to check37, preserving the official goal and the endpoint
residual respectively. The printed counter is a separate runtime
audit only: started/allLengths count rows whose endpoint and length
match the base keys; pending/pendingLengths are the subset whose
endpoints had not passed check37 before this addition.
Imports Early37Indexed and Early37Table.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early37Book.olean Early37Book.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
