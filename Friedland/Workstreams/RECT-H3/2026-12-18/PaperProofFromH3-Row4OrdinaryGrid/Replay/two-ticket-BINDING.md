# Literal shared-data readback for the width-29 two-ticket seat

This packet concerns only (17,71,128;722), receiver 1, seat 36. It
does not establish differential-column origin, the whole receiver, or
GridSpan. No claim is made about chart guards outside this local seat.

The source order is ticket 16 then ticket 15, with physical reindexing
given by the already checked Seat36Order188. Both evaluate on exactly
Raw.sharedY. The receiver, successive successors, donor pivots and
tail pivots use the original chart coordinate order.

* Seat36NatExpr188: cast laws for explicit natural evaluation of the
  literal normalized receiver/ticket expression. In particular, the
  donor transposition is after multiplication by the successor frame,
  and tail rows are selected from the normalized donor frame.
* Seat36BindDonor[15|16]188 and Seat36BindTail[15|16]188: match the
  computed input blocks to the exact numeric chart data; apply its
  right-inverse and normalized-frame identities.
* Seat36BindTicket[15|16]188: evaluate the normalized ticket rows from
  that same raw matrix (no determinant expansion).
* Seat36BindRows188: match archived row assembly order.
* Seat36BindSeat188: multiply that row assembly by the receiver frame,
  obtaining the numeric matrix in Seat36Scaling188.
* Seat36BindClose188: apply previously proved scalar invariance,
  nonzero normalized determinant, and integer specialization over
  arbitrary characteristic-zero fields.

Recreate data with normalized.py and emit.py, then generate binding
modules with genbind.py. Run guarded replay in dependency order with
run_binding_all.sh (one shared lock, one process, fixed moduli).
A report of verified status requires strict and independent kernel
exit 0 for each relevant file. This explanation is not such a report.

Raw row batching: run `python3 splitraw.py` after emit.py to split the literal into bounded chunks. The one monolithic literal hit Lean elaborator recursion depth; this regenerates exactly the same 178 rows.

The parallel physical bridge modules use entirely literal nested
coefficients (zero on every earlier tail and in the projected owner's
annihilator) to connect both masked blocks to the same ambient row
family, subject only to the successor quotient on the common chart.
Replay them after `TwoTicketKernelOrigin188`, in order
`TwoTicketPhysicalOrigin188`, `Seat36Geometry188`, `Seat36Physical188`.
The pure and completion columns, the seat's third projection, and its
receiver integration are separate; this packet is not a full receiver.
