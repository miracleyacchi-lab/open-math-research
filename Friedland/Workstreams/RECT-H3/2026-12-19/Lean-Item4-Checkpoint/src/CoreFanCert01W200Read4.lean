import CoreFanCert01W200Raw

namespace RectangularH3.FortyEight.SmallWide.Certificate01W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem receiptBlock4 :
    ∀ i : Fin 9, i.val/2=4 → ∀ j : Fin 9,
      coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
        (pivot.matrix : Matrix (Fin 9) (Fin 9) (ZMod 1009)) i j := by
  intro i hi j
  apply ZMod.val_injective
  revert i
  revert j
  decide +kernel
#print axioms receiptBlock4

end
end RectangularH3.FortyEight.SmallWide.Certificate01W200
