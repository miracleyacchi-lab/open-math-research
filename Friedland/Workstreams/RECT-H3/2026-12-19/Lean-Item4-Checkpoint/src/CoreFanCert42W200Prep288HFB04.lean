import CoreFanCert42W200PrepData288

namespace RectangularH3.FortyEight.SmallWide.Certificate42W200
open Matrix RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prepHF288_4 : ∀ (i : Fin 4) (j : Fin 13),
    ((D * F) ⟨16+i.val,by have h := i.isLt; omega⟩ j).val = ((0 : Matrix (Fin 21) (Fin 13) (ZMod 1009)) ⟨16+i.val,by have h := i.isLt; omega⟩ j).val := by
  decide +kernel
#print axioms prepHF288_4

end RectangularH3.FortyEight.SmallWide.Certificate42W200
