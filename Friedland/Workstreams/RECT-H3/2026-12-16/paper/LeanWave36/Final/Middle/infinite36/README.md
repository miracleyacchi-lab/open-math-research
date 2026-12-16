# Symbolic nonvacuity at genuinely high reduced denominator

Take j≥2,n≥3 and q=2jn+1, a=2j+q, d=2j−2, x=2dn, p=j(q+1),
b=px, u=(j+q)x−d−1, c=qu, R=pu. The theorem seed_dimensions
supplies the actual grid, the strict inequalities, zero slack, and
rules out every smaller positive denominator for R/c. These are
symbolic (unbounded) parameter ranges, not sampled triples. No
claim of disjointness from unrelated methods or of a global closure.
Depends on Early36Balanced and WideExactRates36.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early36Infinite.olean Early36Infinite.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
