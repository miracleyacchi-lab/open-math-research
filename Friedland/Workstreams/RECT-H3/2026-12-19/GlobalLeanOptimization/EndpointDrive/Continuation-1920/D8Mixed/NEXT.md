# D8 19:20 replay and scope

The predecessor seals (see INPUT-PINS) supply Panel1 numeric packed data and
right word equality, exact donor physical readers 0–5, and the fixed inverse
witness `Panel.R8To12.weight` accepted in panel0. Neither the pack nor donor
readbacks are repeated. The truthful count in STATUS excludes staged proofs.

The restored object order is the one fixed by replay.sh. For an authorized
restart (respect the checkpoint cutoff), the following reproduces missing
dependencies in registered guarded groups:

  replay.sh WORKSPACE D8LargePanel1Read61854 D8LargePanel1Read71854 D8LargePanel1Actual1854 D8LargePanel1R8To121854
  replay.sh WORKSPACE D8LargeCanonicalR8To121854

The product is exactly rows 8–11 and global columns 8–15, not all rows of
panel1. The canonical product uses a splice of the same named frozen witness
and a global row equality branch, not an independent numeric recreation.
The canonical row lemma extends the actual needed lower-triangular function
type across both panels and leaves `rest` unconstrained outside its row span.

Continue the existing small/big panel0 monotone sequence from the first
unaccepted row positions given in STATUS. Use `run-upper.sh WORKSPACE smallRow
largeRow numberOfBatches`. Earlier interval starts (small39, big58) are
historical baselines: do not start at them if their receipts are accepted.
No new panel0 physical coefficient is recomputed. No grid theorem or
official cut is claimed before both exact reduced injections are supplied
to D8GridOfMixed1854.
