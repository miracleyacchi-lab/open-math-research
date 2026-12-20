import G29Small01Peel0Pivot16
import G29Small01Peel0Pivot32
import G29Small01Peel0Pivot48
import G29Small01Peel0First16
namespace RectangularH3.External.G29.Small01.Bank0
open Matrix RectangularH3.SparsePeeling
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
/-- All rows that actually serve as singleton pivots in the physical left bank. -/
theorem all_actual_pivot_rows (i : Fin 1103) (hi : i.val < pivotCount) :
    checkPivot i = true := by
  change i.val < 62 at hi
  by_cases h₀ : i.val < 16
  · exact actual_first16_pivot i h₀
  by_cases h₁ : i.val < 32
  · exact actual_pivot_16 i (by omega) h₁
  by_cases h₂ : i.val < 48
  · exact actual_pivot_32 i (by omega) h₂
  exact actual_pivot_48 i (by omega) hi
#print axioms all_actual_pivot_rows
end
end RectangularH3.External.G29.Small01.Bank0
