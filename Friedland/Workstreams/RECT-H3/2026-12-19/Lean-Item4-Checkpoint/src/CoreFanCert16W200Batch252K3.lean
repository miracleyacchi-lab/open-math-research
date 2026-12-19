import CoreFanCert16W200Data
import CoreFanCert16W200Raw


namespace RectangularH3.FortyEight.SmallWide.Certificate16W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock12 :
    ∀ i : Fin 25, i.val/2=12 → ∀ j : Fin 25,
      corePackedMul200 25 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock12

end
end RectangularH3.FortyEight.SmallWide.Certificate16W200

namespace RectangularH3.FortyEight.SmallWide.Certificate16W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock12 :
    ∀ i : Fin 25, i.val/2=12 → ∀ j : Fin 25,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 25) (Fin 25) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock12

end
end RectangularH3.FortyEight.SmallWide.Certificate16W200
