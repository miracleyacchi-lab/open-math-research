import CoreFanCert42W200PrepData288

namespace RectangularH3.FortyEight.SmallWide.Certificate42W200
open Matrix RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prepHFL288_3 : ∀ (i : Fin 1) (j : Fin 13),
    ((FL * F) ⟨12+i.val,by have h := i.isLt; omega⟩ j).val = ((1 : Matrix (Fin 13) (Fin 13) (ZMod 1009)) ⟨12+i.val,by have h := i.isLt; omega⟩ j).val := by
  decide +kernel
#print axioms prepHFL288_3

end RectangularH3.FortyEight.SmallWide.Certificate42W200
