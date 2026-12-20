import G29OrdinaryFastPoints
import G29PivotFixtures
namespace RectangularH3.External.G29
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
theorem plupilot_pair : fastPointPair01 0 34 = (35,35) := by decide +kernel
theorem plupilot_perm : pivotRowPerm01 0 34 = 34 := by
  apply Fin.ext
  decide +kernel
#print axioms plupilot_pair
#print axioms plupilot_perm
end RectangularH3.External.G29
