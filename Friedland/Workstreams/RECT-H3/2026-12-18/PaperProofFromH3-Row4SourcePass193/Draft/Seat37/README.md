# Receiver 1, second overlap seat (17,71,128;722)

Uncompiled Lean drafts, not a verified theorem. Seat 37 uses original
owners 16 and 15 with evaluations 721 and 677 and mixed widths 1 and
2. Five identical Seat36 chart inputs are reused. Only cuts 13-by-1
and 12-by-2 and ten new completion rows are needed. Exact normalized
seat determinant is 2200 modulo 65521.

Regenerate arithmetic leaves with python3 generate.py, then python3
generate_bind.py. The generators check all shared inputs, the new
inverses, and exact normalized rank. Lean verification order:
- Seat37Numeric194 and Seat37Tail15Data194/Seat37Tail16Data194.
- Seat37Coordinates194, Seat37ExtendedRaw194: labels and chart-source
  restriction equalities, no separate choice of chart.
- Seat37Tail15Bind194/Seat37Tail16Bind194, Seat37AssembledRead194,
  Seat37SharedRank194: actual normalized input and shared rank,
  reusing five chart proofs from the earlier Seat36 lane.
- Seat37Geometry194 and Seat37Physical194: exact same original address
  and derivative membership of both masked blocks.
- Seat37Polynomial194, Seat37AllColumnOrigin194, Seat37BothPhysical194:
  all 26 pure and 3 mixed readbacks, then same-mark simultaneous
  rank and physical membership for BOTH overlap seats at a nonzero
  common chart guard. No exhaustive verification of all guards on
  the deliberately zero-filled witness.

Open: strict and kernel verification here, previously unverified
shared arithmetic binding of Seat36, 42 other seats of receiver 1
(29 pure-only, 13 single-ticket), and the receiver's common third
projection for 44 groups. No receiver or GridSpan is claimed.
