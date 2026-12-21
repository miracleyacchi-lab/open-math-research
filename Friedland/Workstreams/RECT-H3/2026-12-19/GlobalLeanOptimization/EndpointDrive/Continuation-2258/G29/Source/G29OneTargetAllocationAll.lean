import G29OneTargetAllocation0
import G29OneTargetAllocation1
import G29OneTargetAllocation2
import G29OneTargetAllocation3
import G29OneTargetAllocation4

namespace RectangularH3.G29OneTarget
private theorem range_split :
    List.range 25 =
      List.range' 0 5 ++ List.range' 5 5 ++ List.range' 10 5 ++
      List.range' 15 5 ++ List.range' 20 5 := by decide +kernel

theorem all_donors_checked (i : Fin 25) : donorOK i.val = true := by
  have h : (List.range 25).all donorOK = true := by
    rw [range_split]
    simp only [List.all_append, checked_0.1, checked_1.1, checked_2.1, checked_3.1, checked_4.1] <;> rfl
  exact List.all_eq_true.mp h _ (List.mem_range.mpr i.isLt)

theorem all_receivers_checked (g : Fin 25) : receiverOK g.val = true := by
  have h : (List.range 25).all receiverOK = true := by
    rw [range_split]
    simp only [List.all_append, checked_0.2, checked_1.2, checked_2.2, checked_3.2, checked_4.2] <;> rfl
  exact List.all_eq_true.mp h _ (List.mem_range.mpr g.isLt)

#print axioms all_donors_checked
#print axioms all_receivers_checked
end RectangularH3.G29OneTarget
