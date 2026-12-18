import SplitR14JointPrefix185

namespace RectangularH3.SmallWide.Split185
open RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split178

/-- Exact paired NEAR12 instance at the critical rank. The prefix
contains every receiver, so the single raw witness spans all axes. -/
theorem gridSpan_paired_pilot : GridSpan 15 66 118 (expected 15 66 118) := by
  change GridSpan 15 66 118 593
  exact pilot_grid_of_receiver_prefix receivers_prefix14

#print axioms gridSpan_paired_pilot
end RectangularH3.SmallWide.Split185
