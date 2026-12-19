import CoreFanCert39W200PrepData288

namespace RectangularH3.FortyEight.SmallWide.Certificate39W200
open Matrix RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prepHF288_5 : ∀ (i : Fin 4) (j : Fin 19),
    ((D * F) ⟨20+i.val,by have h := i.isLt; omega⟩ j).val = ((0 : Matrix (Fin 32) (Fin 19) (ZMod 1009)) ⟨20+i.val,by have h := i.isLt; omega⟩ j).val := by
  decide +kernel
#print axioms prepHF288_5

end RectangularH3.FortyEight.SmallWide.Certificate39W200
