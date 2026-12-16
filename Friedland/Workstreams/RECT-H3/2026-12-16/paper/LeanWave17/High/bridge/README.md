# Balanced-minor bridges to the actual mixed incidence

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
After FortyEightMinorSupport and FortyEightIncidenceExit, compile
FortyEightMinorExit using -j1 -M3000 -DwarningAsError=true. Named
axiom checks attached; independent kernel verification is separate.

M, conditional. minor_mixed_data builds MixedData directly from the
maximal-minor condition, positive coefficient rank, actual common
quotient incidence bound, vanishing of the cut forms on the quotient
preimage, and nonowner evaluation (8). Exact tight frames are unnecessary
here. No full spark is required at the final configuration.

O. The geometric passage to balanced owner data, outside evaluation,
incidence and interval obligations of the enclosing proof remain open.

M. Compile FortyEightMinorScale after FortyEightMinorBalance and
FortyEightIncidence. balance_incidence gives actual nonzero row scalings
for every full-spark N × ρ list, 0 < ρ ≤ N, satisfying MaximalBases
without increasing the rank of the full incidence. It applies before a
specialization limit. The two bridge lemmas do not identify the initial
and final configurations of that limit.
