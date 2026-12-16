# Genuine projected thirteen-head witness
Use Lean 4.33.1 and mathlib 0df444a360eaa60ab8c11dca51a86af692955474 with the direct pinned inputs and their dependencies on LEAN_PATH.

    sha256sum -c SHA256SUMS
    export LEAN_PATH="$PWD:$LEAN_PATH"
    lean -j1 -M6000 -DwarningAsError=true --root=. -o SteinerThirteenExample23.olean SteinerThirteenExample23.lean
    leanchecker -v SteinerThirteenExample23

The strict long-axis format (28,353,1901) has the exact grid witness at the expected rank 8242, via the thirteen-head theorem with 634 coordinate planes (1902 then project down), exterior residues 0 and 1. A Nat-only gate computation shows this example is outside the old expanded binary, seven-head tri, Wide even-axis, odd tail, and matching predicates. This is not a claim of separation from all earlier results.

SteinerThirteenExample23 passed Lean compilation and the printed standard-axiom audit; an independent leanchecker receipt is not present at this snapshot.
