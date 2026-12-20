import G29Small01Peel0
namespace RectangularH3.External.G29.Small01.Bank0
open Matrix RectangularH3.SparsePeeling
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
theorem actual_pivot_receipt_32 : checkPivotRange 32 16 = true := by decide +kernel
theorem actual_pivot_32 (i : Fin 1103) (hl : 32 ≤ i.val) (hh : i.val < 48) :
    checkPivot i = true := takeRange 32 16 actual_pivot_receipt_32 i hl hh
#print axioms actual_pivot_32
end
end RectangularH3.External.G29.Small01.Bank0
