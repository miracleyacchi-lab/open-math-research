import CoreFanCert42W200PrepData288

namespace RectangularH3.FortyEight.SmallWide.Certificate42W200
open Matrix RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prepHU288_3 : ∀ (i : Fin 4) (j : Unselected149 17 9 × Fin 2),
    ((U * UR) (unselectedRow288 ⟨12+i.val,by have h := i.isLt; omega⟩) j).val = ((1 : Matrix (Unselected149 17 9 × Fin 2) (Unselected149 17 9 × Fin 2) (ZMod 1009)) (unselectedRow288 ⟨12+i.val,by have h := i.isLt; omega⟩) j).val := by
  decide +kernel
#print axioms prepHU288_3

end RectangularH3.FortyEight.SmallWide.Certificate42W200
