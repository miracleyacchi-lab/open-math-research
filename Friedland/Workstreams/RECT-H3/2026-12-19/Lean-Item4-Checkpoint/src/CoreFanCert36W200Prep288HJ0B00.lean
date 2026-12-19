import CoreFanCert36W200PrepData288

namespace RectangularH3.FortyEight.SmallWide.Certificate36W200
open Matrix RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prepHJ0288_0 : ∀ (i : Fin 8) (j : Fin 3),
    ((U * J) (unselectedRow288 ⟨0+i.val,by have h := i.isLt; omega⟩) j).val = ((0 : Matrix (Unselected149 17 9 × Fin 1) (Fin 3) (ZMod 1009)) (unselectedRow288 ⟨0+i.val,by have h := i.isLt; omega⟩) j).val := by
  decide +kernel
#print axioms prepHJ0288_0

end RectangularH3.FortyEight.SmallWide.Certificate36W200
