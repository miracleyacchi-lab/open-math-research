# All separate-budget integer partitions by a single residue

For c≥2, RL=Ec+s and nonnegative integer variables, full_iff proves
two-block dimension-cost feasibility iff R and c are not coprime or
L≤s·m, where m is the least nonnegative inverse of R modulo c in
the coprime case. The noncoprime construction uses one common-divisor
piece. many_iff collapses the last parts of every feasible list of
length at least two and positive widths, and supplies the converse.
Thus all_parts is exact for the existence of *some* nontrivial list
of independently paid blocks, not an assertion for a prescribed
number of parts. This obstruction concerns integer costs only; it is
not a tangent-rank theorem or a proof that a coupled method fails.
Depends on Early36Farey and Mathlib.Data.ZMod.Basic.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early36FareyFull.olean Early36FareyFull.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
