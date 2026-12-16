import U35Reg13
import U35Reg14
import U35Reg15
import U35Reg16
import U35Reg17
import U35Reg18
import U35Reg19
import U35Reg20
import U35Reg21
import U35Reg22
import U35Reg23
import U35Reg24

namespace RectangularH3.SplitBatch27.Upper35
set_option maxHeartbeats 3000000

/-- Witnesses for every non-simple rank-plateau endpoint in the specified strip. -/
theorem routes13to24 {a : Nat} (hal : 13 ≤ a) (hau : a ≤ 24) :
    ∀ {z}, z ∈ compact a 30 → Routed z := by
  have ha : a=13 ∨ a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 ∨ a=19 ∨ a=20 ∨ a=21 ∨ a=22 ∨ a=23 ∨ a=24 := by omega
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @routed13
  · exact @routed14
  · exact @routed15
  · exact @routed16
  · exact @routed17
  · exact @routed18
  · exact @routed19
  · exact @routed20
  · exact @routed21
  · exact @routed22
  · exact @routed23
  · exact @routed24

#print axioms routes13to24
end RectangularH3.SplitBatch27.Upper35
