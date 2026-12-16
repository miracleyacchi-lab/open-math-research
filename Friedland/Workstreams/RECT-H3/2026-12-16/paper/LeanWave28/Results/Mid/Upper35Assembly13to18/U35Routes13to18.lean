import U35Reg13
import U35Reg14
import U35Reg15
import U35Reg16
import U35Reg17
import U35Reg18

namespace RectangularH3.SplitBatch27.Upper35
set_option maxHeartbeats 3000000

/-- Witnesses for every non-simple rank-plateau endpoint in the specified strip. -/
theorem routes13to18 {a : Nat} (hal : 13 ≤ a) (hau : a ≤ 18) :
    ∀ {z}, z ∈ compact a 30 → Routed z := by
  have ha : a=13 ∨ a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 := by omega
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · exact @routed13
  · exact @routed14
  · exact @routed15
  · exact @routed16
  · exact @routed17
  · exact @routed18

#print axioms routes13to18
end RectangularH3.SplitBatch27.Upper35
