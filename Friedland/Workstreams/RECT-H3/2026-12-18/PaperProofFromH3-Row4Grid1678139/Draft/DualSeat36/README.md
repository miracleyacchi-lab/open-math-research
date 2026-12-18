# Seat 36 shared open and original column draft

This directory contains **uncompiled draft Lean**, not a new verified
theorem or completed receiver. Nothing modifies the verified physical
and numerical modules.

* `PairedSeatFiniteOpen193.lean`: finite family of square polynomial
  matrices, each nonsingular at *some* evaluation, plus an arbitrary
  nonzero ambient guard. A product of determinants gives one evaluation
  satisfying every rank and guard. No block rank arithmetic or repeated
  numeric certificates.
* `Seat36Open193.lean`: build the exact symbolic two-ticket seat and
  two successor pivot polynomials, evaluate them functorially, and join
  the seat rank and geometry guards. Depends on the unverified earlier
  `Seat36BindClose188` and `Seat36SharedPhysical188`. The only needed
  contents from those are the common integer seat rank and two
  particular nonzero successor pivots. Both geometric lift lemmas in
  `Seat36Physical188` were already verified.
* `Seat36AllColumnOrigin193.lean`: identify each of the 25 pure
  original columns as 14 earlier-tail and 11 ordinary columns; the
  other 4 are the previously checked genuine two-ticket rows. Construct
  both middle and third labels in the archive's order. Relate these
  columns to the polynomial seat **transpose**. Join the seat's
  nonzero rank and ordinary middle chart guard, proving a conditional
  route to full 29-column membership at one mark configuration.
* `audit_origins.py` reads numeric rosters and checks these origin
  tags and exact third labels. It is not a Lean check.

Verification order after the old concrete arithmetic binding is ready:
finite open, Seat36 open, then all-column origin. The first file has no
concrete computational obligations and can be verified independently.
Still missing: verifying its draft Lean sources, slot-specific third
projection/packing with the other seats of receiver 1, and the other
receivers. Proving this one seat is not a receiver or GridSpan.
