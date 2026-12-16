# Integer-height ribbon at an unbounded slope and denominator

For j≥2, t≥0, n≥t+2, v≤t and q=j((t+1)n+v)+1, balanced_seed
constructs the actual ribbon with p=j(q+t), first axis 2j, width
(2j−2)(q−1). The two parcel widths use n and n+1; the auxiliary
slots are exactly inherited, and total owners are p. The theorem
balanced_rate gives the critical integer grid whenever a=2j+qk,
q≤a, width≤b, q divides c, q·expected=p·c and the usual Strict
conditions hold. These are explicit sufficient conditions, not a global
solution. Depends on Early36Scaled and WideSymmetricFinal36.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early36Balanced.olean Early36Balanced.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
