import CoreFanCert36W200PrepData288

namespace RectangularH3.FortyEight.SmallWide.Certificate36W200
open Matrix RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prepHP288_6 : ∀ (i : Fin 4) (j : Fin 32),
    ((pivotLeft D e * DR) ⟨24+i.val,by have h := i.isLt; omega⟩ j).val = ((1 : Matrix (Fin 32) (Fin 32) (ZMod 1009)) ⟨24+i.val,by have h := i.isLt; omega⟩ j).val := by
  decide +kernel
#print axioms prepHP288_6

end RectangularH3.FortyEight.SmallWide.Certificate36W200
