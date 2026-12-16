# Four-row fourth long gap

Let (a=4,c=b+6). If (bge13), the exact critical rank is (2b+4):
this follows from `long_rank_iff` at (m=4), where
(4(4+4)<2b+4+4). Write (b=6n+s), (0le s<6).
Then (nge2), so the checked old donor construction satisfies
(4le2n). The three old charts for zero, one, and two tail coordinates
give respectively (s=0,1,2).

For (s=3,4,5), use the previously proved augmented Cauchy tail chart.
For each receiver slot the tail has two pair coordinates and (s-2)
additional coordinates, one for each selected transfer colour. Its
tail donor has a different label from the receiver and its colour is
distinct from every other selected transfer colour. The old augmented
Cauchy system then has one extra donor column and one extra receiver row
in each selected colour. The remaining two tail coordinates are killed
by the two genuine direct equations at a single marked label. The
previous chart theorem already intersects these local test opens with
the H and ordinary-span conditions, and transports the resulting
actual tangent witness to the integer grid.

The new label assignments (ordinary slots are denoted by L0,L1 and
dependent slots by R0,R1,R2,R3) are:

- **Three tail labels.** Use ordinary extra labels at L0,L1,R0, of
  colours 0,1,2. At R1,R2,R3 the dependent extra label has colour 0,1,2,
  respectively, and the same-colour tail label gives its donor. The
  ordinary extra labels use a different tail label as donor.
- **Four tail labels.** Use ordinary extra labels at L0,L1,R0,R1.
  The two slots R2 and R3 receive dependent colour pairs ({0,1})
  and ({2,3}). Their reserved owner colours are 1 and 2 and their
  tail donor colours are the indicated pairs. Each ordinary extra
  label uses the next two distinct colours cyclically.
- **Five tail labels.** Use ordinary extra labels at L0,L1,R0,R1,R2.
  All dependent labels are marked R3; it uses transfer colours 0,1,2
  and has reserved owner colour 2. Each ordinary extra label uses
  the next three distinct colours cyclically.

These assignments and their colour and noncollision conditions are
proved in Lean. They are finite *routing* checks, not finite rank checks
or extrapolation in (n). Thus `fourth_gap_large` proves every
(bge13) without a residue or parity condition.

The strict cases (b<13) are exactly (5le ble12).
The cases (5le ble9) reuse certified instances. For (b=10,11,12),
the three new finite ternary right inverses prove exact maximal rank
at ranks 23, 25, 27. In each case the literal Jacobian identities are
checked inside Lean and transported to the integer grid. They complete
the stated strip via `fourth_gap_all`.
