# Rectangular H3 Lean continuation — Wave 9

This is a **partial formalization** of strict rectangular H3, not a closed
proof of the official theorem. The `SubmissionWave9` equivalence narrows the
remaining grid problem after supplying already verified certificates;
`Wave9Divisible`, `Wave9Nine`, and `Wave9Four` separately prove the new
certificates. Keep them in separate import units to avoid compounding memory.

M/Lean: the long axis c ≥ a+b−2 is covered when a or b divides the critical
rank. All strict a=b=9 is covered, with 21 new c values (36–56). For a=4
and E=L+2, only (b,c)=(11,25),(25,66),(27,72) remain for the Lean proof.
In the short-axis hard G59 branch, the actual Jacobian lift from the graph
is proved; a single low row has an explicit graph and verified grid lift.

C: the three four-row pressure formats have factored GF(5) exact-arithmetic
candidate witnesses, archived for replay. They are not Lean certificates.

O: the full theorem still needs the remainder, notably long nondivisible
ranks where neither dimension divides, the short-axis conditions outside
verified lifts, and the outstanding finite/near-diagonal proof obligations.
No claim of official Left to Solve acceptance. Contact is verified
supporting work, not a proof of general noncontained-obstruction exclusion.
