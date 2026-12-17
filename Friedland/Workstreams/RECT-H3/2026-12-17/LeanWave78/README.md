# RECT-H3: variable-plane charts and proof interfaces

This is an incremental Lean checkpoint, **not** a proof of the official rectangular H3 theorem.

- SIX (SMALL_SEAM §2): a plane with bijective pivot projection is uniquely the graph of a linear map; a g-by-w chart has g*w coefficient slots. The support-lift preimage has exact dimension equal to the kernel plus the supported output subspace when that subspace is in the range. Given the support differential and its fixed-support kernel rank, the rank-nullity charge follows. The family-level fibre and realized-derivative arguments are not proved here.
- EARLY: consecutive packets fit distinct remainder slots when their length is at most the modulus, and the allocation of Q positions has at most ceil(Q/e) occurrences per slot. The join with actual tangent rows is not claimed.
- MARKED: a single parameter realizes all the injectivity conditions on the common chart, given local witnesses and the denominator-clearing identities. The paper-specific witnesses still need to be supplied.
- CENTERED: matrix label rows and the rank-one box are identified with the verified projection. The full donor kernel is not claimed.
- LINEAR_NEAR: the canonical next-owner quotient has exactly the graph kernel, and the projected first-order row loses its owner term. This is not an analytic limit or a global rank conclusion.

Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474; one compiler process with -M3350 -j1 -DwarningAsError=true. Logs contain the compiler axiom audit. Compile from the previously verified branch with imports from Waves76–77 on LEAN_PATH; compile PaperLiftPreimage78 before PaperLiftRank78. These runs are local Lean checks, not official checker acceptance.
