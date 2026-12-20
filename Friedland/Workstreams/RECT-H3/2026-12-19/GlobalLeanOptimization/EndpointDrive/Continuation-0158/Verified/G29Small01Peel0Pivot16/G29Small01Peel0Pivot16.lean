import G29Small01Peel0
namespace RectangularH3.External.G29.Small01.Bank0
open Matrix RectangularH3.SparsePeeling
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
theorem actual_pivot_receipt_16 : checkPivotRange 16 16 = true := by decide +kernel
theorem actual_pivot_16 (i : Fin 1103) (hl : 16 ≤ i.val) (hh : i.val < 32) :
    checkPivot i = true := takeRange 16 16 actual_pivot_receipt_16 i hl hh
#print axioms actual_pivot_16
end
end RectangularH3.External.G29.Small01.Bank0
