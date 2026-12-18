# Item 4: receiver 2 closed at the actual physical slice

First paired format (15,66,118;593). Continuation of the
[receiver-2 nested construction](../PaperProofFromH3-Row4Receiver2Nested/README.md).
No changes to item 13.

* `r2_nested_middle_projected`: the literal polynomial columns agree
  with the actual ordered physical rows. The equality of the raw middle
  vector is checked on each of the four banks, independent of the chosen
  local rank witness.
* `r2CanonicalS_fixed` and `r2CanonicalE_fixed`: the physical donor
  and successor charts are exactly those used by the common polynomial
  rank result. `r2Data_exists` supplies one literal middle tuple with
  all necessary head and donor-minor gates, and a single third tuple.
* `receiver2_ready` and `receiver2_full_slice`: for one fixed physical
  raw configuration, all 1,053 projected columns have the corresponding
  actual origins and full quotient span. The head and incoming products
  fill the complete 66×118 slice (7,788 coordinates).
* `receiver2_single_guard`: the joint matrix is polynomial in the same
  raw middle and third variables. Local rank witnesses need not agree
  across receivers. For receiver 2 the readback is valid at *any* joint
  point off its nonzero guard, provided the joint matrix has full rank.
  The third factors need not be coordinate vectors at that joint point.
  This is the interface for the existing global assembly theorem.

The final physical slice module passed strict Lean in 4.297 s and
independent kernel in 8.977 s; see exact logs for each module.
The recorded elapsed time between receiver closures includes pauses
between manual research requests and is not an execution-time sample.
Do not extrapolate from it to all 13 top-level items.

Receivers 0, 1 and 2 are individually closed. This does not assert
a common point for all 15 receivers, nor GridSpan for this format.

[Receiver 3 Lean sources and exact replay](../PaperProofFromH3-Row4Receiver3/README.md).
