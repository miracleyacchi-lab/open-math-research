# Rectangular H3 item 4: checked construction progress

The target is the exact Left to Solve rectangular H3 statement
`Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3`.
This is not a complete proof or a submission. The earlier checkpoint
notes still apply to the shared reserve and charge terminal.

- The literal complex tangent witness is equivalent to full rank of the
  actual marked Jacobian, with marks chosen before the test tensor.
  Negating the witness gives an actual maximal-rank defective mark
  configuration and a nonzero conormal of maximal slice rank on that
  rank stratum (`CoreFanLiteralDefect293`).
- A fixed maximal-rank pivot yields one genuine Gale/conormal arc for
  each compatible first-order variation, from the literal equations;
  the relation quotient and original pair equations are retained.
  The word numerator and its first coefficient are read from that
  same arc (`CoreFanMotionGaleArc291`, `CoreFanMotionThird292`,
  `CoreFanMotionReadout293`, `CoreFanMotionRowRange294`,
  `CoreFanMotionDescent295`).
- The quotient can be produced with one fixed pivot and compatible
  first derivatives in every chart coordinate (`CoreFanMultiPivot290`).

Still missing: realize the entire joint record/contact chart on a genuine
generic defective family and use it to produce the required obstruction.
The verified maximum and the fixed-pair arcs alone do not establish
the needed joint tangent lift, nor close item 4.

The source is pinned to Lean 4.33.1 and the mathlib checkout in
research commit `d367950139538e540e52769a5f49dd9bf3ef0db7`.
See `VERIFIED-ENTRYPOINTS` and the executable replay instructions.

The literal maximal defect also holds on a nonempty polynomial open in
the full mark coordinate space; it meets every independently established
principal open there (`CoreFanLiteralRankOpen294`). The verified contact
lower-bound step constructs a single common quotient for all outside
labels once their exact quotient ranks are supplied
(`CoreFanContactCommon292`).

## Further checked results

- For the second selector row ((h=q=5)), all ten local rank gates
  and the vertex and prefix checks now assemble into one actual common
  configuration with reserved slots (`CoreFanOfficialRowOne287`). The
  checked catalog as a whole contains 28 out of 76 exact local gates.
- `CoreFanMultiMarked293` verifies the horizontal chart: one family
  of literal mark products and quotients realizes the required ordinary
  graph derivatives, simultaneously.
- `CoreFanMotionSupportRank297` derives the support differential rank
  from the actual Gale variations and labelled fibre dimensions, not
  from a separately asserted numerical derivative rank.
- `CoreFanGram298` supplies a conormal equation solver invariant under
  row relabeling, with a nonempty Gram guard when the selected columns
  have a real form and a full-column-rank seed. `CoreFanProjectedKernel299`
  expresses the projected kernel by a polynomial matrix on a principal
  open. These do not yet identify all actual contact and reserve data
  with a single defective chart.
