import CoreFanCert00W200Data

namespace RectangularH3.FortyEight.SmallWide.Certificate00W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock2 :
    ∀ i : Fin 9, i.val/2=2 → ∀ j : Fin 9,
      corePackedMul200 9 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock2

end
end RectangularH3.FortyEight.SmallWide.Certificate00W200
