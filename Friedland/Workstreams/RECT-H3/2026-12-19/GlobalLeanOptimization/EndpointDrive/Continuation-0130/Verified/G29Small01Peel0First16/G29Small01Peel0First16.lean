import G29Small01Peel0
namespace RectangularH3.External.G29.Small01.Bank0
open Matrix RectangularH3.SparsePeeling
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
theorem actual_first16_pivot_receipt : checkPivotRange 0 16 = true := by decide +kernel

/-- The first sixteen ordered rows satisfy the original peeled-bank predicate. -/
theorem actual_first16_pivot (i : Fin 1103) (hi : i.val < 16) :
    checkPivot i = true :=
  takeRange 0 16 actual_first16_pivot_receipt i (Nat.zero_le _) hi
#print axioms actual_first16_pivot
end
end RectangularH3.External.G29.Small01.Bank0
