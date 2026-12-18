# Item 4: nested receiver-2 column origins, ordering and rank construction

First paired format (15,66,118;593), successor to the
[receiver-2 unit block](../PaperProofFromH3-Row4Receiver2Unit/README.md).
No change to item 13.

* `r2_nested_unit_origin` checks the 236 actual unit rows within the
  nested seats (120 completion, 18 ordinary, 98 pure) against
  the exact third mark, and gives genuine physical provenance when
  the existing full chart and complementary minor gates hold.
* `r2_core_row_origin` checks the tail position, survival position
  and third mark for the other 88 rows, with actual masked-core
  provenance for donor 0 or 14 on the specified frames. This geometry
  is independent of the local rank specialization.
* `r2_nested_literal_origin` combines both kinds into all 324 genuine rows on one tuple and in the exact receipt order.
* The bank-to-physical readback also agrees on each surviving donor-frame position, not just on which columns are combinations.
* `r2SlotsEquiv` covers precisely all 39 projected slots. The checked
  column permutations preserve the physical raw middle and third
  labels in the order supplied by the paper/receipt. The four-bank
  equivalence preserves the reserved successor rows instead of treating
  them as arbitrary external completion rows.
* `frozen_nested_local` proves a generic local rank witness on the
  actual frozen polynomial matrix, for arbitrary ordered banks and
  supplied independent coefficient seed. The Vandermonde version
  supplies that seed under the dimension and cutoff hypotheses,
  without computing 27-by-27 inverses. `frozen_nested_column`
  identifies the literal projection at any common raw point.
* The typed actual label maps instantiate the frozen rank theorem for all 12 nested seats via `r2_nested_literal_local`.
* `r2_projected_common_fixed` makes all 39 actual middle matrices
  simultaneously full rank, with the frozen successor chart chosen by
  head width and compatible with an arbitrary nonzero polynomial guard.
  This spans the 27×39 receiving quotient of the symbolic seat matrix.
  The remaining step for receiver 2 is to identify its exact columns
  with the physical midpoint readback on the common chart (and
  assemble the entire receiver slice), not to redo local rank.

Separate strict and independent kernel receipts are under `Proof/`;
the `Replay/` inputs capture the original pinned sources and logs.
Finite table checks are not themselves rank or simultaneous geometry
proofs. The full receiver and the subject format are not marked closed.

## Measured checks in this packet

The exact 236-row unit origin module took 27.673 s for strict Lean and
9.870 s for independent kernel replay. The 88-row core table took
4.689 s and 8.447 s, and their physical assembly took 4.446 s and
8.690 s. The generic polynomial construction took 4.690 s and 6.343 s.
The all-39 common rank took 4.046 s and 8.742 s. These are successful build times; we do not compare incomplete
receiver 2 end-to-end against the completed receiver 1.

[Receiver 2 actual full slice and shared-point interface](../PaperProofFromH3-Row4Receiver2Closed/README.md).
