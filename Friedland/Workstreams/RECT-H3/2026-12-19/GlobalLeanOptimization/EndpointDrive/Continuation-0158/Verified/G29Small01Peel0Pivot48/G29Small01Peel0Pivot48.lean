import G29Small01Peel0
namespace RectangularH3.External.G29.Small01.Bank0
open Matrix RectangularH3.SparsePeeling
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
theorem actual_pivot_receipt_48 : checkPivotRange 48 14 = true := by decide +kernel
theorem actual_pivot_48 (i : Fin 1103) (hl : 48 ≤ i.val) (hh : i.val < 62) :
    checkPivot i = true := takeRange 48 14 actual_pivot_receipt_48 i hl hh
#print axioms actual_pivot_48
end
end RectangularH3.External.G29.Small01.Bank0
