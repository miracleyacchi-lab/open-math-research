import CoreFanCert42W200PrepData288

namespace RectangularH3.FortyEight.SmallWide.Certificate42W200
open Matrix RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prepHJ0288_1 : ∀ (i : Fin 8) (j : Fin 5),
    ((U * J) (unselectedRow288 ⟨8+i.val,by have h := i.isLt; omega⟩) j).val = ((0 : Matrix (Unselected149 17 9 × Fin 2) (Fin 5) (ZMod 1009)) (unselectedRow288 ⟨8+i.val,by have h := i.isLt; omega⟩) j).val := by
  decide +kernel
#print axioms prepHJ0288_1

end RectangularH3.FortyEight.SmallWide.Certificate42W200
