# Row 4 lowerSeamWide: actual simultaneous late-shift step

A draft Lean implementation of the residue-avoidance step in
SEAM_9_24.md, at pin 5c58829710602c07debca018ee104c7769434c83.
The guarded scalar constants and their exact Strict-H3 specialization
are imported from the checked SmallWideUnboundedSeam148; no geometry
or full-width certificate is assumed or reproved.

- `seam_common_avoidance192`: each owner/residue forbids at most
  one shift in the actual window, proved by Nat.ModEq cancellation.
  A union bound chooses one shift for all owners.
- `seam_common_late_shift192`: derives the forbidden card count
  from the cyclic mean-minus-minimum bound (1), with Q_i calculated
  at D-1. This proves the actual residue disjunction
  r_i=0 or q_i+2≤r_i; it does not assume the forbidden cardinality.
- `seam_actual_late_shift192`: uses actual critical rank, owner
  quotient and seam assumptions to specialize the chosen window and
  each consecutive-bit divisor through upper_smallwide_actual148.
- `seam_shift_preserves_balance192`: the integration respects the
  original integer cyclic balances.

The remaining arithmetic bridge is the bound (1) for the actual
normalized SEVEN cyclic sums and its mechanical bits. The existing
late mixed width lemma may then consume q_i+2≤r_i. The early
deficient-core branch and genuine projected-slot/full tangent lift
of GATES §§3.1–3.3 remain open. This is not a proof of lowerSeamWide,
the fourth item, or a numerical rank calculation.

Both this file and the independent future-terminal dispatch example
are draft sources. No Lean process started. Import the checked
SmallWideUnboundedSeam148 on the matching runner and add this
single module for eventual strict and independent review.
