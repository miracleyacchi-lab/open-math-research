# Rectangular H3: direct-four completion work and first-axis-five cases

Parent: `5ac508f75e69ba599dba370a71c2a1f8b0fd70d1`.
Target: `c=a+b+1`, the third gap of the exact strict rectangular H3,
using the original bounded integer grid and its original critical rank.

## M — Lean-checked proofs

- `DirectFour/ThirdFourActualCapacity103.lean` constructs the original
  physical packet plan and proves every size, slot and delivery condition
  for the exact direct-four gate at (a≥6, b≥17).
  `ThirdFourGridAssembly103` verifies the use of every argument against
  `Target.GridSpan`, explicitly taking the stored geometric theorem as
  an input.
- `Five/ThirdFiveInitial103.lean` proves `GridSpan` for all (a=5),
  (5≤b≤19), (c=b+6). `ThirdFourFiveSmall103.lean` proves the
  five even widths 20, 22, 24, 26 and 28. In particular (b=24) is
  certified without relying on the attempted single-shift capacity.
  All twenty use exact typed splits, not ambient-size matrix rank tests.
- `Five/ThirdShortShiftPlan103.lean` creates real packets of width at
  most 4 by distributing the remainder between distinct size-4 packets.
  The actual first-axis-five direct-four branch above (b=28) satisfies
  the slot and delivery capacities in `ThirdFiveActualCapacity103).
  The actual-width injectivity and receiver list lemmas validate
  the weaker local fitting condition with the true packet destinations.
- `Pointwise/ThirdPointwiseNumericTransport103.lean` extracts the
  exact class-indexed Hall, slot and signed delivery inputs from each
  successful mask test. This does not prove an exhaustive selector.
- `Portable/` records a clean Lean rebuild of the four previous
  exceptional cases without any custom elaborator; only the two tiny
  Boolean checks were changed to `decide +kernel`. This is not the
  upstream Left to Solve checker.

## Scope

The direct-four branch is now closed for all \(a≥5\), \(b≥17\) at
the original rank gate:
`third_gap_direct_four_unified103` is a literal `GridSpan` conclusion,
with no geometric parameter or deferred assumption. Both the \(a=5\)
and \(a≥6\) subtheorems, and their union, passed strict compilation and
separate kernel replay with only standard axioms. The exact 126-project-module
geometry dependency closure was rebuilt. The already verified \(a=4\)
family is separate.

This is the direct-four branch, not the full third gap. The non-equality
finite rectangle coverage and canonical nonnegative geometry remain
open here.

3 of 13 full PaperInputs fields are complete. The planning bundle count remains as
previously recorded (76 remaining). No official submission
or checker pass is claimed.
