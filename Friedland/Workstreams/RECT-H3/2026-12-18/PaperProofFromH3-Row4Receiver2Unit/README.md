# Item 4: receiver 2 unit block, full third chart, and a fixed-chart bridge

First paired format (15,66,118;593), successor to
[the receiver-2 unit third factors](../PaperProofFromH3-Row4ReservedSuccessor/README.md).
Item 13 is untouched.

* `listedUnitBlock` turns one list length/distinctness/range check per
  seat into an ordered actual middle-label embedding, not a numeric
  matrix rank test. `r2_unit_middle_common` obtains rank 27 on all 27
  unit-only seats on the same middle tuple, compatible with any specified
  nonzero polynomial guard. `r2_unit_joint_columns` pairs the middle
  and third projections in literal receipt order.
* `r2_unit_origin` shows actual mixed-derivative origins of their 729
  rows at any common tuple satisfying the full head/minor chart guard.
  The previous symbolic nonvanishing theorem supplies that guard.
* `r2_full_third_with_units_and_nested` uses one literal third chart for
  all 39 seats: 729 unit-only and 324 nested/mixed rows. Mixed-seat order
  is the exact receipt order, not yet an ordered middle projection
  theorem. The complementary 12 middle ranks and their genuine row
  origins, followed by assembly, still remain.
* `nested_axes_frozen_reserved_successor` keeps the SAME quotient chart
  through different local successor row permutations: the quotient gains
  a nonzero pivot determinant scalar, absorbed by the input lift so that
  the required seed is unchanged exactly. It supplies the fixed-chart
  linear witness, not the final raw-polynomial extraction for all seats.

## Timing

`Replay/Bench.log`: 40 successful fixed modules from the receiver-0
closed, receiver-1 common/closed, and reserved-successor packets. The
strict compile + independent kernel pair has median 11.662 s (range
7.968–35.692 s); strict peak across this sample is 3.040 GiB.
Excludes authoring, failed attempts, proof discovery, queuing and artifact
publication. It is not a benchmark of the official checker. For elapsed
wall-clock calibration, receiver 0 closure commit 49b4926b4 was at
11:14:46 JST and receiver 1 closure 8d65b465a at 11:33:56 JST, 19m10s
apart. Extrapolating that observed interval to thirteen remaining
receiver slices gives 4h09m10s for slices only, before joint assembly.
This is a serial same-pace scenario, not an estimate of closure of item 4
or all of H3. Speedup or a new proof obstruction can change it.

[Receiver 2 nested rows and generic frozen polynomial](../PaperProofFromH3-Row4Receiver2Nested/README.md).
