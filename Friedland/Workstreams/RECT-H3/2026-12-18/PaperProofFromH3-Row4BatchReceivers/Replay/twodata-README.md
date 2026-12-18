# Exact numeric readback data for (17,71,128;722), receiver 1, seat 36

Run `python3 normalized.py <W186 two-ticket input directory>`, then
`python3 emit.py`. The first script independently reconstructs the
fixed Park–Miller seed in the 178 raw rows used by this one local
witness, checks all seven pivot right inverses and normalized kernel
identities, reproduces all 841 entries from the row factors, and verifies
the matrix SHA256, without repeating the pre-existing rank test.
The second emits shape-indexed Lean certificates with finite dot
products in Nat, then transports to the residue field. Training or
probabilistic rank guesses play no role.

Binding the seven concrete numeric matrices successively to the actual
nested `TicketChart` expressions remains a separate obligation. Zero
fill in the raw matrix is only for a local rank witness. The numeric
checks do not show physical tangent origin or produce GridSpan.

## Finite verification order

1. Check the generic `TwoTicketNumeric188` once.
2. Check the seven `Seat36Chart*188` leaves separately. Each has two
   independent finite checks, for the right inverse and top block
   equation. Range checking is implicit in the typed matrix shape; all
   data vectors are generated to the declared dimensions.
3. Check `Seat36Scaling188` against the previous pinned
   `TwoTicketRank187`; this checks actual per-entry equality with the
   independently ranked explicit matrix and all 29 factors nonzero.
4. Connect to the nested formula. Definitions `Seat36Raw*188` start
   this connection for the receiver and both physical successor charts.
   The donor chart input is the transposed product of the true owner
   rows and corresponding normalized successor frame. The tail chart
   input is the prior normalized frame restricted to the earlier
   positions. This dependency must be checked by Lean, not trusted from
   the Python replay. The remaining normalized tickets and seat are
   products/reindexings of these same matrices. Retain the common
   `sharedY` at every stage.

Archived ordering uses pure positions 0--7, donor-16 masked combinations
at 8--10, pure 11--18, donor-15 combination at 19, and completions
20--28. Apply the receiver scalar once to every row, then the two ticket
scalars only on their masked blocks. Row scales switch to column scales
when the physical matrix convention transposes the final seat.
