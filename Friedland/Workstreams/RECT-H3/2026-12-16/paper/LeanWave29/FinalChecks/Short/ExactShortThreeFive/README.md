# Exact small short-axis residual: 3 + 5

With the Wave 28 assemblies on LEAN_PATH, the reduction is checked by:

    sha256sum -c SHA256SUMS
    lean -j1 -M4600 -DwarningAsError=true -o ShortSmallRoster29.olean ShortSmallRoster29.lean

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The prior 6+9 reduction and the two independently established roster
equivalences are composed by their shared original lists. The resulting
statement is about SmallRefined21, not the entire original H3 statement.
Its list entries are (b,c-b), so the outstanding triples at this snapshot
are (10,92,97), (10,133,136), (10,154,155), (12,62,65), (12,69,70),
(12,89,95), (12,120,124), (12,139,141). This theorem does not assume or
provide GridSpan at those eight entries. DIRECT manifests pin the build
and direct import identities. The log records the elaboration and axiom
check, not a fresh transitive replay.
