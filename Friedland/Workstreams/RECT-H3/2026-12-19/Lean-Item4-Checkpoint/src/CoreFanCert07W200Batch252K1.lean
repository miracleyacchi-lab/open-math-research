import CoreFanCert07W200Data
import CoreFanCert07W200Raw


namespace RectangularH3.FortyEight.SmallWide.Certificate07W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem inverseBlock6 :
    ∀ i : Fin 14, i.val/2=6 → ∀ j : Fin 14,
      corePackedMul200 14 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  decide +kernel
#print axioms inverseBlock6

end
end RectangularH3.FortyEight.SmallWide.Certificate07W200

namespace RectangularH3.FortyEight.SmallWide.Certificate07W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock6 :
    ∀ i : Fin 14, i.val/2=6 → ∀ j : Fin 14,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 14) (Fin 14) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock6

end
end RectangularH3.FortyEight.SmallWide.Certificate07W200
