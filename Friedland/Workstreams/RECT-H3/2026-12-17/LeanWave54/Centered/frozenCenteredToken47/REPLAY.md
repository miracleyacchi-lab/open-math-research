# Replay
Validate SHA256SUMS. Use Lean 4.33.1, with the standard core available.

    lean -j1 -M1450 -DwarningAsError=true --root=. -o CenteredToken45.olean CenteredToken45.lean

The accepted compiler log reports exact axioms. A separate guarded
leanchecker run could replay this object and is not counted here.
