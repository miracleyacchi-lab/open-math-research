import CoreFanCert42W200PrepData288

namespace RectangularH3.FortyEight.SmallWide.Certificate42W200
open Matrix RectangularH3.SmallWide.RepChart153
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prepHJ1288_0 : ∀ (i : Fin 5) (j : Fin 5),
    ((JL * J) ⟨0+i.val,by have h := i.isLt; omega⟩ j).val = ((1 : Matrix (Fin 5) (Fin 5) (ZMod 1009)) ⟨0+i.val,by have h := i.isLt; omega⟩ j).val := by
  decide +kernel
#print axioms prepHJ1288_0

end RectangularH3.FortyEight.SmallWide.Certificate42W200
