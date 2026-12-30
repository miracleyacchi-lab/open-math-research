import FBDP29TrimSelectedSymbolic2039

/- Exact source-only additional branches authorized by coordinator.
   Preserve FBDP29Trim unchanged and do not alter U2. -/
namespace RectangularH3.Reduction980
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

theorem trimFA1275_DP29 :
    RectangularH3.Backwards107.YearEnd.Box193 (RectangularH3.Reduction980.box1160 RectangularH3.Reduction980.done1275 (RectangularH3.Reduction980.box1160 RectangularH3.Reduction980.done1161 RectangularH3.Reduction980.pendingFA)) ↔
      RectangularH3.Backwards107.YearEnd.Box193 (RectangularH3.Reduction980.box1160 paidFB_DP29 (RectangularH3.Reduction980.box1160 RectangularH3.Reduction980.done1275 (RectangularH3.Reduction980.box1160 RectangularH3.Reduction980.done1161 RectangularH3.Reduction980.pendingFA))) :=
  RectangularH3.Reduction980.trim1160 _ _ validFB_DP29

/-- FA-only new trim, preserving old exact FB. -/
theorem trimFinite1275_FADP29 :
    RectangularH3.Reduction980.finite1275 ↔
      RectangularH3.Backwards107.YearEnd.Box193 (RectangularH3.Reduction980.box1160 paidFB_DP29 (RectangularH3.Reduction980.box1160 RectangularH3.Reduction980.done1275 (RectangularH3.Reduction980.box1160 RectangularH3.Reduction980.done1161 RectangularH3.Reduction980.pendingFA))) ∧
      RectangularH3.Backwards107.YearEnd.Box193 (RectangularH3.Reduction980.box1160 RectangularH3.Reduction980.done1275 (RectangularH3.Reduction980.box1160 RectangularH3.Reduction980.done1161 RectangularH3.Reduction980.pendingFB)) := by
  unfold RectangularH3.Reduction980.finite1275
  exact and_congr trimFA1275_DP29 Iff.rfl

/-- Independent identical positive predicate applied on both finite leaves.
    This is not a proof of either remaining leaf. -/
theorem trimFinite1275_BothDP29 :
    RectangularH3.Reduction980.finite1275 ↔
      RectangularH3.Backwards107.YearEnd.Box193 (RectangularH3.Reduction980.box1160 paidFB_DP29 (RectangularH3.Reduction980.box1160 RectangularH3.Reduction980.done1275 (RectangularH3.Reduction980.box1160 RectangularH3.Reduction980.done1161 RectangularH3.Reduction980.pendingFA))) ∧
      RectangularH3.Backwards107.YearEnd.Box193 (RectangularH3.Reduction980.box1160 paidFB_DP29 (RectangularH3.Reduction980.box1160 RectangularH3.Reduction980.done1275 (RectangularH3.Reduction980.box1160 RectangularH3.Reduction980.done1161 RectangularH3.Reduction980.pendingFB))) := by
  unfold RectangularH3.Reduction980.finite1275
  exact and_congr trimFA1275_DP29 trimFB1275_DP29

#print axioms trimFA1275_DP29
#print axioms trimFinite1275_FADP29
#print axioms trimFinite1275_BothDP29
end RectangularH3.Reduction980
