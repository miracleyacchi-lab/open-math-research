# Actual overflow rows

Replay PacketOverflowLift, PacketOverflowPivot, PacketOverflowActual
(Lean 4.33.1 with -j1 -M3072; see logs).

- tail_cancel promotes zero ordinary residual coefficients to a zero
  tensor for arbitrary middle and third quotient sections.
- own_last_mem and own_middle_mem are the actual own-direction tangent arms.
- pivot_lift_relation transports a per-slot linear F lift to a genuine
  pre-limit relation, with the correction lying in the actual own arm span.
- lift_joint sums the actual first-arm ordinary rows, subtracts the own
  arms and cancels the full pivot before normalization. Its output is one
  ambient drift, retaining all receivers through the same weights.
- specified_actual accepts **any prescribed** full-slot weights solving
  the projected F lift conditions, not independent choices by receiver.
  actual_from_dependency chooses such lifts when F is onto.

The coordinate demand chart checked in Wave 10 produces dependencies at
fixed quotients/sections. Receiver geometry must still pin a common
coefficient map that achieves the required receiver products, certify the
moving pivot charts simultaneously, and execute packet isolation/remaining
integer routing. This release gives the actual lift, not a new H3 range.
