import CoreFanCert01W200Data

namespace RectangularH3.FortyEight.SmallWide.Certificate01W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock3 :
    ∀ i : Fin 9, i.val/2=3 → ∀ j : Fin 9,
      corePackedMul200 9 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock3

end
end RectangularH3.FortyEight.SmallWide.Certificate01W200
